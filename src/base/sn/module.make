SRC += src/base/sn/snCom.c src/base/sn/snGia.c src/base/sn/snRead.c src/base/sn/snRetime.c src/base/sn/snSec.c
SRC += src/base/sn/snAigCost.c src/base/sn/snGen.c src/base/sn/snCec.c

# Also rebuild the shared arithmetic and context-aware blaster without automatic dependencies.
src/base/sn/snGia.o: $(ABCSRC)/src/base/sn/snBlast2.h $(ABCSRC)/src/base/sn/snBlastConst.h
src/base/sn/snCom.o src/base/sn/snAigCost.o src/base/sn/snGia.o: $(ABCSRC)/src/base/sn/snProfile.h
src/base/sn/snCom.o src/base/sn/snAigCost.o src/base/sn/snGia.o: $(ABCSRC)/src/base/sn/snStructure.h
