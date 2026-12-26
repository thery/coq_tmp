# Build with the rocq92-tofix switch: make
all: src/Makefile.rocq
	$(MAKE) -C src -f Makefile.rocq

src/Makefile.rocq: src/_RocqProject
	cd src && rocq makefile -f _RocqProject -o Makefile.rocq

clean: src/Makefile.rocq
	$(MAKE) -C src -f Makefile.rocq clean
	rm -f src/Makefile.rocq src/Makefile.rocq.conf

test: all
	cd tests && for f in *.v; do rocq c -q -w -notation-overridden -R ../src ItautoMC $$f || exit 1; done

.PHONY: all clean test
