PUBLISH ?= math-publish
PYTHON ?= python3
export LEAN_NUM_THREADS ?= 2
export MATHLIB_NO_CACHE_ON_UPDATE ?= 1

.PHONY: all paper verify replay compare windows figures hexagon arxiv release review plan palomar clean

all: paper verify

paper hexagon:
	$(PUBLISH) build hexagon

verify:
	$(PUBLISH) verify
	$(PYTHON) verification/verify.py --check-report

replay:
	$(PYTHON) verification/verify.py --replay

compare:
	cd lean && lake build Paper.Counter
	cd lean && lake env lean --run Histograms.lean 1 16384 | $(PYTHON) ../verification/compare.py 16384

windows:
	cd lean && lake build windowCounts
	$(PYTHON) verification/windows.py

figures:
	uv run --no-project --python 3.13 --with matplotlib==3.11.2 python paper/anc/plots.py

arxiv:
	$(PUBLISH) build arxiv

release:
	$(PUBLISH) release
	$(PYTHON) verification/bundle.py

review:
	$(PYTHON) verification/review.py

palomar:
	$(PUBLISH) palomar check

plan:
	$(PUBLISH) hexagon plan

clean:
	rm -rf build
