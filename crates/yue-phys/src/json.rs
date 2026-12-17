//! 最小 JSON 解析器（对象/数组/字符串转义与代理对/数字语法/重复字段拒绝）。

#![forbid(unsafe_code)]

use super::{PhysError, MAX_JSON_DEPTH};

#[derive(Clone, Debug, PartialEq)]
pub(crate) enum Json {
    Null,
    Bool(bool),
    Number(String),
    Str(String),
    Array(Vec<Json>),
    Object(Vec<(String, Json)>),
}

struct Parser<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> Parser<'a> {
    fn new(text: &'a str) -> Self {
        Self {
            bytes: text.as_bytes(),
            pos: 0,
        }
    }

    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.pos).copied()
    }

    fn skip_ws(&mut self) {
        while matches!(self.peek(), Some(b' ' | b'\n' | b'\r' | b'\t')) {
            self.pos += 1;
        }
    }

    fn parse_value(&mut self, depth: usize) -> Result<Json, PhysError> {
        self.skip_ws();
        match self.peek() {
            Some(b'{') => {
                if depth >= MAX_JSON_DEPTH {
                    return Err(PhysError::JsonTooDeep);
                }
                self.parse_object(depth + 1)
            }
            Some(b'[') => {
                if depth >= MAX_JSON_DEPTH {
                    return Err(PhysError::JsonTooDeep);
                }
                self.parse_array(depth + 1)
            }
            Some(b'"') => self.parse_string().map(Json::Str),
            Some(b't') => self.expect_literal(b"true", Json::Bool(true)),
            Some(b'f') => self.expect_literal(b"false", Json::Bool(false)),
            Some(b'n') => self.expect_literal(b"null", Json::Null),
            Some(b'-' | b'0'..=b'9') => self.parse_number(),
            _ => Err(PhysError::MalformedJson),
        }
    }

    fn expect_literal(&mut self, lit: &[u8], value: Json) -> Result<Json, PhysError> {
        if self.bytes.get(self.pos..self.pos + lit.len()) == Some(lit) {
            self.pos += lit.len();
            Ok(value)
        } else {
            Err(PhysError::MalformedJson)
        }
    }

    fn parse_object(&mut self, depth: usize) -> Result<Json, PhysError> {
        self.pos += 1;
        let mut entries = Vec::new();
        self.skip_ws();
        if self.peek() == Some(b'}') {
            self.pos += 1;
            return Ok(Json::Object(entries));
        }
        loop {
            self.skip_ws();
            if self.peek() != Some(b'"') {
                return Err(PhysError::MalformedJson);
            }
            let key = self.parse_string()?;
            self.skip_ws();
            if self.peek() != Some(b':') {
                return Err(PhysError::MalformedJson);
            }
            self.pos += 1;
            let value = self.parse_value(depth)?;
            entries.push((key, value));
            self.skip_ws();
            match self.peek() {
                Some(b',') => self.pos += 1,
                Some(b'}') => {
                    self.pos += 1;
                    return Ok(Json::Object(entries));
                }
                _ => return Err(PhysError::MalformedJson),
            }
        }
    }

    fn parse_array(&mut self, depth: usize) -> Result<Json, PhysError> {
        self.pos += 1;
        let mut items = Vec::new();
        self.skip_ws();
        if self.peek() == Some(b']') {
            self.pos += 1;
            return Ok(Json::Array(items));
        }
        loop {
            items.push(self.parse_value(depth)?);
            self.skip_ws();
            match self.peek() {
                Some(b',') => self.pos += 1,
                Some(b']') => {
                    self.pos += 1;
                    return Ok(Json::Array(items));
                }
                _ => return Err(PhysError::MalformedJson),
            }
        }
    }

    fn parse_string(&mut self) -> Result<String, PhysError> {
        self.pos += 1;
        let mut out = Vec::new();
        loop {
            let b = self.peek().ok_or(PhysError::MalformedJson)?;
            self.pos += 1;
            match b {
                b'"' => {
                    return String::from_utf8(out).map_err(|_| PhysError::MalformedJson);
                }
                b'\\' => {
                    let esc = self.peek().ok_or(PhysError::MalformedJson)?;
                    self.pos += 1;
                    match esc {
                        b'"' => out.push(b'"'),
                        b'\\' => out.push(b'\\'),
                        b'/' => out.push(b'/'),
                        b'b' => out.push(0x08),
                        b'f' => out.push(0x0C),
                        b'n' => out.push(b'\n'),
                        b'r' => out.push(b'\r'),
                        b't' => out.push(b'\t'),
                        b'u' => {
                            let first = self.parse_hex4()?;
                            let code = if (0xD800..=0xDBFF).contains(&first) {
                                if self.peek() != Some(b'\\') {
                                    return Err(PhysError::MalformedJson);
                                }
                                self.pos += 1;
                                if self.peek() != Some(b'u') {
                                    return Err(PhysError::MalformedJson);
                                }
                                self.pos += 1;
                                let second = self.parse_hex4()?;
                                if !(0xDC00..=0xDFFF).contains(&second) {
                                    return Err(PhysError::MalformedJson);
                                }
                                0x1_0000
                                    + ((u32::from(first) - 0xD800) << 10)
                                    + (u32::from(second) - 0xDC00)
                            } else if (0xDC00..=0xDFFF).contains(&first) {
                                return Err(PhysError::MalformedJson);
                            } else {
                                u32::from(first)
                            };
                            let ch = char::from_u32(code).ok_or(PhysError::MalformedJson)?;
                            let mut buf = [0u8; 4];
                            out.extend_from_slice(ch.encode_utf8(&mut buf).as_bytes());
                        }
                        _ => return Err(PhysError::MalformedJson),
                    }
                }
                0x00..=0x1F => return Err(PhysError::MalformedJson),
                _ => out.push(b),
            }
        }
    }

    fn parse_hex4(&mut self) -> Result<u16, PhysError> {
        let end = self.pos.checked_add(4).ok_or(PhysError::MalformedJson)?;
        let slice = self
            .bytes
            .get(self.pos..end)
            .ok_or(PhysError::MalformedJson)?;
        if !slice.iter().all(u8::is_ascii_hexdigit) {
            return Err(PhysError::MalformedJson);
        }
        let text = std::str::from_utf8(slice).map_err(|_| PhysError::MalformedJson)?;
        let value = u16::from_str_radix(text, 16).map_err(|_| PhysError::MalformedJson)?;
        self.pos = end;
        Ok(value)
    }

    fn parse_number(&mut self) -> Result<Json, PhysError> {
        let start = self.pos;
        if self.peek() == Some(b'-') {
            self.pos += 1;
        }
        match self.peek() {
            Some(b'0') => {
                self.pos += 1;
                if matches!(self.peek(), Some(b'0'..=b'9')) {
                    return Err(PhysError::MalformedJson);
                }
            }
            Some(b'1'..=b'9') => self.consume_digits(),
            _ => return Err(PhysError::MalformedJson),
        }
        if self.peek() == Some(b'.') {
            self.pos += 1;
            if !matches!(self.peek(), Some(b'0'..=b'9')) {
                return Err(PhysError::MalformedJson);
            }
            self.consume_digits();
        }
        if matches!(self.peek(), Some(b'e' | b'E')) {
            self.pos += 1;
            if matches!(self.peek(), Some(b'+' | b'-')) {
                self.pos += 1;
            }
            if !matches!(self.peek(), Some(b'0'..=b'9')) {
                return Err(PhysError::MalformedJson);
            }
            self.consume_digits();
        }
        let text = std::str::from_utf8(&self.bytes[start..self.pos])
            .map_err(|_| PhysError::MalformedJson)?;
        Ok(Json::Number(text.to_string()))
    }

    fn consume_digits(&mut self) {
        while matches!(self.peek(), Some(b'0'..=b'9')) {
            self.pos += 1;
        }
    }
}

pub(crate) fn parse_json(text: &str) -> Result<Json, PhysError> {
    let mut parser = Parser::new(text);
    let value = parser.parse_value(0)?;
    parser.skip_ws();
    if parser.pos != parser.bytes.len() {
        return Err(PhysError::MalformedJson);
    }
    Ok(value)
}

pub(crate) fn object_entries(value: &Json) -> Result<&[(String, Json)], PhysError> {
    match value {
        Json::Object(entries) => Ok(entries),
        _ => Err(PhysError::MalformedJson),
    }
}

pub(crate) fn field<'a>(
    entries: &'a [(String, Json)],
    name: &'static str,
) -> Result<Option<&'a Json>, PhysError> {
    let mut found: Option<&Json> = None;
    for (key, value) in entries {
        if key == name {
            if found.is_some() {
                return Err(PhysError::DuplicateField(name));
            }
            found = Some(value);
        }
    }
    Ok(found)
}

pub(crate) fn required<'a>(
    entries: &'a [(String, Json)],
    name: &'static str,
) -> Result<&'a Json, PhysError> {
    field(entries, name)?.ok_or(PhysError::MissingField(name))
}

pub(crate) fn as_u64(value: &Json, name: &'static str) -> Result<u64, PhysError> {
    match value {
        Json::Number(text) => text
            .parse::<u64>()
            .map_err(|_| PhysError::InvalidNumber(name)),
        _ => Err(PhysError::WrongFieldType(name)),
    }
}

pub(crate) fn as_u32(value: &Json, name: &'static str) -> Result<u32, PhysError> {
    let value = as_u64(value, name)?;
    u32::try_from(value).map_err(|_| PhysError::InvalidNumber(name))
}

pub(crate) fn as_f32(value: &Json, name: &'static str) -> Result<f32, PhysError> {
    match value {
        Json::Number(text) => text
            .parse::<f32>()
            .map_err(|_| PhysError::InvalidNumber(name)),
        _ => Err(PhysError::WrongFieldType(name)),
    }
}

pub(crate) fn as_str<'a>(value: &'a Json, name: &'static str) -> Result<&'a str, PhysError> {
    match value {
        Json::Str(text) => Ok(text),
        _ => Err(PhysError::WrongFieldType(name)),
    }
}

pub(crate) fn as_vec3(value: &Json, name: &'static str) -> Result<[f32; 3], PhysError> {
    let items = match value {
        Json::Array(items) if items.len() == 3 => items,
        Json::Array(_) => return Err(PhysError::InvalidNumber(name)),
        _ => return Err(PhysError::WrongFieldType(name)),
    };
    Ok([
        as_f32(&items[0], name)?,
        as_f32(&items[1], name)?,
        as_f32(&items[2], name)?,
    ])
}
