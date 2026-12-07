# Standalone Makefile for G2 Sextic Twist Ordinate-SymY_3 + Block-Wiedemann Artifact

UNAME_S := $(shell uname -s)
UNAME_M := $(shell uname -m)

ifeq ($(UNAME_S),Darwin)
  CC ?= /usr/bin/clang
  ifeq ($(UNAME_M),arm64)
    ARCH_FLAGS ?= -mcpu=apple-m1
  else
    ARCH_FLAGS ?= -march=native
  endif
else
  CC ?= cc
  ARCH_FLAGS ?= -march=native
endif

PYTHON ?= python3
CFLAGS := -std=c11 -O3 $(ARCH_FLAGS) -pthread -Wall -Wextra -Werror
LDFLAGS := -pthread -lm
TARGET := g2_symy3_mt_engine

.PHONY: all smoke certify bench bench-bw8 profile clean

all: $(TARGET)

$(TARGET): g2_symy3_mt_engine.c
	$(CC) $(CFLAGS) $< -o $@ $(LDFLAGS)

# Quick ~1.6 s smoke test on BLS381type_q50131 (unplanted SHA-256 target, 100% [k_rec]G == Q)
smoke: $(TARGET)
	./$(TARGET) -t 4 -B 4 --only-q 50131 --json smoke_q50131.json

# Bit-exact certification of BN254, BLS12-381, BLS12-377, BW6-761, BLS24-315 (~58 s)
certify:
	PYTHONDONTWRITEBYTECODE=1 $(PYTHON) certify_full_pairing_family.py

# Full 8-core BW(B=4) benchmark up to q=230,683 (36-bit #E') + 1/4/8 thread scaling (~75 s)
bench: $(TARGET)
	./$(TARGET) -t 8 -B 4 --scale-threads --json bw4_benchmark.json

# 8-core BW(B=8) comparison up to q=165,379
bench-bw8: $(TARGET)
	./$(TARGET) -t 8 -B 8 --max-q 170000 --json bw8_benchmark.json

# Linear algebra architectural profile (par_spmv vs BW B=2,4,8 on q=50,131)
profile: $(TARGET)
	./$(TARGET) -t 8 --profile-la

clean:
	rm -f $(TARGET) smoke_q50131.json bw4_benchmark.json bw8_benchmark.json full_pairing_family_cert.json
