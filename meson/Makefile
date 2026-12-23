# NANO: nano's sources (nano-core.elpi, nano.elpi), branch meson-nanofaith.
NANO ?= ../../coq_tmp-meson-nanofaith/meson/nano

all: Makefile.rocq nanocheck/nano-rocq.elpi
	$(MAKE) -f Makefile.rocq

Makefile.rocq: _RocqProject
	rocq makefile -f _RocqProject -o Makefile.rocq

# One Elpi file for the tactic nano (MesonNano.v): Rocq-Elpi does not
# resolve nano's accumulate directives, the files are put together.
nanocheck/nano-rocq.elpi: $(NANO)/nano-core.elpi $(NANO)/nano.elpi nanocheck/tofcheck.elpi
	cat $^ | grep -v '^accumulate ' > $@

clean: Makefile.rocq
	$(MAKE) -f Makefile.rocq clean

.PHONY: all clean
