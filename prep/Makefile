# prep: the preprocessor of the first-order provers of meson/ (README.md).
# The Elpi files of elpi/ are read by the tactics that use them (meson/);
# only the Rocq files are compiled here.
all: Makefile.rocq
	$(MAKE) -f Makefile.rocq

Makefile.rocq: _RocqProject
	rocq makefile -f _RocqProject -o Makefile.rocq

clean: Makefile.rocq
	$(MAKE) -f Makefile.rocq clean

.PHONY: all clean
