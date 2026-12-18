CXX ?= g++
CXXFLAGS := -O3 -std=c++17 -frounding-math -fno-fast-math -ffp-contract=off -Wall -Wextra
OMPFLAGS := -fopenmp
PYTHON ?= python3

.PHONY: all check-arb replay-arb clean

all: joint8d_riesz test_rigorous_iv test_v4_derivs_arb

joint8d_riesz: joint8d_riesz.cpp riesz_eval.hpp rigorous_iv.hpp
	$(CXX) $(CXXFLAGS) $(OMPFLAGS) -o $@ joint8d_riesz.cpp -lm

test_rigorous_iv: test_rigorous_iv.cpp riesz_eval.hpp rigorous_iv.hpp
	$(CXX) $(CXXFLAGS) -o $@ test_rigorous_iv.cpp -lm

test_v4_derivs_arb: test_v4_derivs_arb.cpp riesz_eval.hpp rigorous_iv.hpp
	$(CXX) $(CXXFLAGS) -o $@ test_v4_derivs_arb.cpp -lm

check-arb: test_rigorous_iv test_v4_derivs_arb
	./test_rigorous_iv .
	./test_v4_derivs_arb .
	$(PYTHON) -B -O verify_against_arb.py .
	$(PYTHON) -B -O verify_v4_derivs_arb.py .

replay-arb:
	$(PYTHON) -B -O replay_15_to_16_arb.py ../logs/cert_15_to_16_arb.txt

clean:
	rm -f joint8d_riesz test_rigorous_iv test_v4_derivs_arb \
	      arb_check_elem.txt arb_check_8d.txt arb_check_v4_derivs.txt
