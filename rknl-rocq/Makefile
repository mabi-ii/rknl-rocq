# Builds with either Coq (>= 8.18) or Rocq (>= 9.0).
COQMAKEFILE := $(shell command -v coq_makefile 2>/dev/null)
ifeq ($(COQMAKEFILE),)
  GEN  := rocq makefile
  COQC := rocq c
else
  GEN  := coq_makefile
  COQC := coqc
endif

all: Makefile.coq
	$(MAKE) -f Makefile.coq

Makefile.coq: _CoqProject
	$(GEN) -f _CoqProject -o Makefile.coq

# Axiom audit: every "Print Assumptions" in test/Sanity.v must report
# "Closed under the global context".  Adding a query strengthens the check.
sanity: all
	@$(COQC) -Q theories RKNL test/Sanity.v > test/sanity.log 2>&1 || { cat test/sanity.log; exit 1; }
	@q=$$(grep -c '^Print Assumptions' test/Sanity.v); \
	 c=$$(grep -c 'Closed under the global context' test/sanity.log); \
	 if [ "$$q" -eq "$$c" ]; then echo "OK: $$c/$$q results closed under the global context"; \
	 else echo "FAIL: only $$c/$$q results are axiom-free"; cat test/sanity.log; exit 1; fi

clean:
	-$(MAKE) -f Makefile.coq clean
	rm -f Makefile.coq Makefile.coq.conf test/sanity.log test/*.vo test/*.vok test/*.vos test/*.glob test/.*.aux

.PHONY: all sanity clean
