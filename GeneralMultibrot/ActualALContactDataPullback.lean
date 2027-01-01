/- The actual full and trimmed contact registries restrict to one
measurable transverse stratum by precomposition, retaining exactly
the same physical paths and ordinal times. -/
module
public import GeneralMultibrot.ActualALMeasuredTrimOffsets
@[expose] public section
noncomputable section
open Set Function MeasureTheory
open GeneralMultibrot.RouteOrder GeneralMultibrot.ActualALRawContactRead
open GeneralMultibrot.ActualALWindowCutChoice
namespace GeneralMultibrot.ActualALContactDataPullback
variable {X Y:Type}[MeasurableSpace X][MeasurableSpace Y]
variable {n:ℕ}(A:Arch ℂ (Option (Fin n)))(Prim:Finset (Fin n))
variable (f:Y→X)(hf:Measurable f)
def pullFull(D:FullContacts A Prim (Λ:=X)):FullContacts A Prim (Λ:=Y) where
  g:=D.g∘f
  eval:=D.eval.comp ((hf.comp measurable_fst).prodMk measurable_snd)
  l:=D.l∘f
  r:=D.r∘f
  low:=fun y=>D.low (f y)
  high:=fun y=>D.high (f y)
  lt:=fun y=>D.lt (f y)
  cont:=fun y=>D.cont (f y)
  N:=D.N∘f
  count:=D.count.comp hf
  t:=fun i=>D.t i∘f
  time:=fun i=>(D.time i).comp hf
  sorted:=fun y=>D.sorted (f y)
  exact:=fun y=>D.exact (f y)
  all:=fun y=>D.all (f y)
  start:=fun y=>D.start (f y)
  finish:=fun y=>D.finish (f y)
def pullTrim(C:ContactData A (Λ:=X)):ContactData A (Λ:=Y) where
  g:=C.g∘f
  evalMeas:=C.evalMeas.comp ((hf.comp measurable_fst).prodMk measurable_snd)
  N:=C.N∘f
  countMeas:=C.countMeas.comp hf
  t:=fun i=>C.t i∘f
  timeMeas:=fun i=>(C.timeMeas i).comp hf
  positive:=fun y=>C.positive (f y)
  cont:=fun y=>C.cont (f y)
  order:=fun y=>C.order (f y)
  timeWin:=fun y=>C.timeWin (f y)
  contact:=fun y=>C.contact (f y)
  boundary:=fun y=>C.boundary (f y)
  clear:=fun y=>C.clear (f y)
theorem actual_pull_free (C:ContactData A (Λ:=X))(i:ℕ)(y:Y):
    y∈free A (pullTrim A f hf C) i↔f y∈free A C i:=Iff.rfl
end GeneralMultibrot.ActualALContactDataPullback
