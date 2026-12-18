PYTHON ?= python3
LIB := PlaneCompletion
PAPERS := paper
EXAMPLES := check_completion.py check_one_sided.py
ALGEBRA := check_algebra.py

.PHONY: verify paper figures proof audit kernel examples algebra

verify: paper audit kernel examples algebra

paper:
	@mkdir -p build
	@set -e; for p in $(PAPERS); do \
		for pass in 1 2; do \
			pdflatex -halt-on-error -interaction=nonstopmode -output-directory=build $$p.tex >build/$$p.stdout || { tail -40 build/$$p.stdout; exit 1; }; \
		done; \
		if grep -E 'Warning|Overfull|Underfull|Missing character' build/$$p.log; then exit 1; fi; \
		grep 'Output written' build/$$p.log; \
	done

figures:
	$(PYTHON) figures/build.py

proof:
	lake build

audit: proof
	@mkdir -p build
	lake env lean Audit.lean >build/audit.txt
	@test "$$(grep -c '^#print axioms ' Audit.lean)" -gt 0
	@test "$$(wc -l <build/audit.txt)" -eq "$$(grep -c '^#print axioms ' Audit.lean)"
	@test "$$(grep -Fc 'depends on axioms: [propext, Classical.choice, Quot.sound]' build/audit.txt)" -eq "$$(wc -l <build/audit.txt)"
	@echo "Verified $$(wc -l <build/audit.txt) axiom lists."

kernel: proof
	LEAN_NUM_THREADS=2 lake env leanchecker -v $(LIB)

examples:
	@set -e; for example in $(EXAMPLES); do $(PYTHON) $$example; done

algebra:
	@set -e; for check in $(ALGEBRA); do $(PYTHON) $$check; done
