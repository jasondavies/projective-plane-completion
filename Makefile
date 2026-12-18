PYTHON ?= python3
LIB := PlaneCompletion
PAPERS := projective-plane-completion
EXAMPLES := check_completion check_one_sided
ALGEBRA := check_algebra

.PHONY: verify paper figures cache proof audit kernel examples algebra $(EXAMPLES) $(ALGEBRA)

verify: paper
	+PYTHON="$(PYTHON)" bash scripts/check.sh

paper:
	@mkdir -p build
	@set -e; cd paper; for p in $(PAPERS); do \
		for pass in 1 2; do \
			pdflatex -halt-on-error -interaction=nonstopmode -output-directory=../build $$p.tex \
				>../build/$$p.stdout || { tail -40 ../build/$$p.stdout; exit 1; }; \
		done; \
		if grep -E 'Warning|Overfull|Underfull|Missing character' ../build/$$p.log; then exit 1; fi; \
		grep 'Output written' ../build/$$p.log; \
	done

figures:
	$(PYTHON) scripts/build_figures.py

cache:
	lake exe cache get $$(awk '/^public import Mathlib\./ {print $$3}' Challenge.lean $(LIB)/*.lean | sort -u)

proof:
	lake build

audit: proof
	@mkdir -p build
	lake env lean validation/Axioms.lean >build/axioms.txt
	diff -u validation/axioms.txt build/axioms.txt
	@test "$$(grep -Fc 'depends on axioms: [propext, Classical.choice, Quot.sound]' build/axioms.txt)" -eq \
		"$$(grep -c '^#print axioms ' validation/Axioms.lean)"
	@echo "Verified $$(wc -l <build/axioms.txt) axiom lists."

kernel: proof
	LEAN_NUM_THREADS=2 lake env leanchecker -v $(LIB)

examples: $(EXAMPLES)
algebra: $(ALGEBRA)

$(EXAMPLES) $(ALGEBRA):
	@mkdir -p build
	$(PYTHON) scripts/$@.py >build/$@.txt
	diff -u validation/$@.txt build/$@.txt
	@cat build/$@.txt
