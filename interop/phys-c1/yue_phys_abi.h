#ifndef YUE_PHYS_ABI_H
#define YUE_PHYS_ABI_H

#include <stdint.h>
#include <stddef.h>

#ifdef __cplusplus
extern "C" {
#endif

#define YUE_PHYS_ABI_VERSION 1u
#define YUE_PHYS_OK 0
#define YUE_PHYS_ERR_LENGTH (-1)
#define YUE_PHYS_ERR_VERSION (-2)
#define YUE_PHYS_ERR_FLAGS (-3)
#define YUE_PHYS_ERR_FRAME (-4)
#define YUE_PHYS_ERR_RESERVED (-5)
#define YUE_PHYS_ERR_NON_FINITE (-6)
#define YUE_PHYS_ERR_ENERGY (-7)
#define YUE_PHYS_ERR_NORMAL (-8)

/* 固定 64 字节、小端布局。 */
typedef struct yue_phys_impulse_v1 {
    uint32_t abi_version;
    uint32_t flags;
    uint64_t frame;
    float    position[3];
    float    normal[3];
    float    energy;
    uint32_t material_id;
    uint32_t reserved0;
    uint8_t  reserved1[12];
} yue_phys_impulse_v1;

#if defined(__STDC_VERSION__) && __STDC_VERSION__ >= 201112L
_Static_assert(sizeof(yue_phys_impulse_v1) == 64, "yue_phys_impulse_v1 size");
_Static_assert(offsetof(yue_phys_impulse_v1, frame) == 8, "frame offset");
_Static_assert(offsetof(yue_phys_impulse_v1, position) == 16, "position offset");
_Static_assert(offsetof(yue_phys_impulse_v1, normal) == 28, "normal offset");
_Static_assert(offsetof(yue_phys_impulse_v1, energy) == 40, "energy offset");
#endif

uint32_t yue_phys_abi_version(void);
int32_t yue_phys_decode_impulse_v1(const uint8_t input[64], uint64_t frame_count,
                                   yue_phys_impulse_v1 *out);

#ifdef __cplusplus
}
#endif
#endif
