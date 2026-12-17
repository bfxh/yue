#include "yue_phys_abi.h"
#include <string.h>
#include <stdio.h>

static void put_u32(uint8_t *p, uint32_t v) {
    p[0] = (uint8_t)(v); p[1] = (uint8_t)(v >> 8);
    p[2] = (uint8_t)(v >> 16); p[3] = (uint8_t)(v >> 24);
}
static void put_f32(uint8_t *p, float f) { uint32_t v; memcpy(&v, &f, 4); put_u32(p, v); }

int main(void) {
    if (yue_phys_abi_version() != 1u) return 1;
    uint8_t in[64]; memset(in, 0, sizeof in);
    put_u32(in + 0, 1u);
    put_u32(in + 4, 1u);
    in[8] = 7; /* frame = 7 little-endian */
    put_f32(in + 16, 0.0f); put_f32(in + 20, 0.0f); put_f32(in + 24, 1.0f);
    put_f32(in + 28, 0.0f); put_f32(in + 32, 0.0f); put_f32(in + 36, -1.0f);
    put_f32(in + 40, 1.0f);
    put_u32(in + 44, 42u);
    yue_phys_impulse_v1 out; memset(&out, 0xAA, sizeof out);
    int32_t rc = yue_phys_decode_impulse_v1(in, 100, &out);
    if (rc != YUE_PHYS_OK) { fprintf(stderr, "decode failed: %d\n", rc); return 2; }
    if (out.frame != 7 || out.material_id != 42u || out.flags != 1u) return 3;
    if (out.energy != 1.0f || out.normal[2] != -1.0f || out.reserved0 != 0) return 4;
    uint8_t bad[64]; memcpy(bad, in, 64); put_u32(bad + 0, 9u);
    rc = yue_phys_decode_impulse_v1(bad, 100, &out);
    if (rc != YUE_PHYS_ERR_VERSION) { fprintf(stderr, "bad version rc: %d\n", rc); return 5; }
    return 0;
}
