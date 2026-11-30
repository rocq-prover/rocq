Module Type Sig.
End Sig.

Module MyFMapUtil (XMap : Sig).
  Module Domain (XSet : Sig).
    Module XSetUtil := XSet.
  End Domain.
End MyFMapUtil.

Module MakeLike (X : Sig).
  Module XMapUtil := MyFMapUtil X.
  Module D := XMapUtil.Domain X.
End MakeLike.

Module A.
End A.

Module Inst := MakeLike A.
