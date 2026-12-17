#include "yue_phys_abi.h"
#include <stdio.h>
#include <string.h>

int32_t bshsq_render_single_pulse(uint32_t frame, float energy, uint32_t frame_count);
int32_t bshsq_render_double_pulse(uint32_t frame, float energy_a, float energy_b,
                                  uint32_t frame_count);

static void put_u32(uint8_t *p, uint32_t v) {
    p[0] = (uint8_t)v; p[1] = (uint8_t)(v >> 8);
    p[2] = (uint8_t)(v >> 16); p[3] = (uint8_t)(v >> 24);
}
static void put_f32(uint8_t *p, float f) { uint32_t v; memcpy(&v, &f, 4); put_u32(p, v); }

static void make_impulse(uint8_t bytes[64], uint64_t frame, float energy) {
    memset(bytes, 0, 64);
    put_u32(bytes + 0, 1u);
    put_u32(bytes + 4, 1u);
    for (int i = 0; i < 8; ++i) bytes[8 + i] = (uint8_t)(frame >> (8 * i));
    put_f32(bytes + 16, 0.0f); put_f32(bytes + 20, 0.0f); put_f32(bytes + 24, 1.0f);
    put_f32(bytes + 28, 0.0f); put_f32(bytes + 32, 0.0f); put_f32(bytes + 36, -1.0f);
    put_f32(bytes + 40, energy);
    put_u32(bytes + 44, 42u);
}

int main(void) {
    if (yue_phys_abi_version() != 1u) return 1;
    uint8_t raw[64];
    yue_phys_impulse_v1 out;
    int32_t rc;

    make_impulse(raw, 7, 1.0f);
    rc = yue_phys_decode_impulse_v1(raw, 100, &out);
    if (rc != YUE_PHYS_OK || out.frame != 7 || out.material_id != 42u) return 2;
    int32_t pcm = bshsq_render_single_pulse((uint32_t)out.frame, out.energy, 100u);
    if (pcm != 8192) { fprintf(stderr, "single pcm=%d\n", pcm); return 3; }

    make_impulse(raw, 480, 1.0f);
    rc = yue_phys_decode_impulse_v1(raw, 1000, &out);
    if (rc != YUE_PHYS_OK) return 4;
    pcm = bshsq_render_single_pulse(480u, out.energy, 1000u);
    if (pcm != 8192) { fprintf(stderr, "delayed pcm=%d\n", pcm); return 5; }

    pcm = bshsq_render_double_pulse(0u, 1.0f, 1.0f, 16u);
    if (pcm != 16384) { fprintf(stderr, "double pcm=%d\n", pcm); return 6; }

    make_impulse(raw, 7, 0.0f);
    rc = yue_phys_decode_impulse_v1(raw, 100, &out);
    if (rc != YUE_PHYS_OK) return 7;
    pcm = bshsq_render_single_pulse(7u, out.energy, 100u);
    if (pcm != 0) { fprintf(stderr, "silent pcm=%d\n", pcm); return 8; }

    make_impulse(raw, 7, 1.0f);
    put_f32(raw + 28, 0.0f); put_f32(raw + 32, 0.0f); put_f32(raw + 36, 0.0f);
    rc = yue_phys_decode_impulse_v1(raw, 100, &out);
    if (rc != YUE_PHYS_ERR_NORMAL) { fprintf(stderr, "bad normal rc=%d\n", rc); return 9; }

    puts("BSHSQ joint ABI smoke passed");
    return 0;
}
