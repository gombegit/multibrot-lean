/- Countable actual real inverse coordinates, with no global smooth
chart or MRMT of the corrected map. -/
module
public import GeneralMultibrot.ActualPrimitiveRealPhysicalCoordinatePatch
public import GeneralMultibrot.ActualPrimitivePseudoCoverCoarea
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped ENNReal Classical
open GeneralMultibrot.ActualPrimitivePseudoCoverCoarea GeneralMultibrot.ActualPrimitiveRealPhysicalCoordinatePatch
namespace GeneralMultibrot.ActualPrimitiveRealCoordinatePatches
set_option maxHeartbeats 2000000
variable {S:Type}[TopologicalSpace S]{G:S→ℂ}{κ:ℝ}
def Single.pair {E E':Set S}{u v:S→ℂ}{gu gv:S→ℝ≥0∞}{x:S}
    (A:Single (G:=G) (κ:=κ) E u gu x)(B:Single (G:=G) (κ:=κ) E' v gv x):LocalPair (G:=G) (E∩E') u v gu gv x where
  source:=A.source∩B.source
  target:=A.target∩B.target
  one:=A.one
  two:=B.one
  source_open:=A.source_open.inter B.source_open
  mem_source:=⟨A.mem_source,B.mem_source⟩
  inj:=A.inj.mono inter_subset_left
  target_open:=A.target_open.inter B.target_open
  maps:=fun _ h=>⟨A.maps h.1,B.maps h.2⟩
  d₁:= A.diff.mono inter_subset_left
  d₂:= B.diff.mono inter_subset_right
  actual₁:=fun y h=>A.actual y ⟨h.1.1,h.2.1⟩
  actual₂:=fun y h=>B.actual y ⟨h.1.2,h.2.2⟩
  grad₁:=fun y h=>A.grad y ⟨h.1.1,h.2.1⟩
  grad₂:=fun y h=>B.grad y ⟨h.1.2,h.2.2⟩
section Countable
variable [PolishSpace S][MeasurableSpace S][BorelSpace S]
variable {E:Set S}{u:S→ℂ}{gu:S→ℝ≥0∞}

/-- Countable genuine holomorphic inverse charts yield the precise
measurable sheet partition for the gradient energy at κ=1. -/
theorem actual_single_patches (hκ:0≤κ)(hGc:Continuous G)(hE:MeasurableSet E)
    (hLocal:∀x:E,Nonempty (Single (G:=G) (κ:=κ) E u gu x.val)):
    ∃P:Patches (G:=G) E u gu,
      (∀n,InjOn (P.one n) (P.op n))∧
      ∀n z,z∈P.op n→‖fderiv ℝ (P.one n) z‖^2≤κ*|(fderiv ℝ (P.one n) z).det|:=by
  rcases E.eq_empty_or_nonempty with hE0|hNE
  · subst E
    let P:Patches (G:=G) (∅:Set S) u gu:=
      {piece:=fun _=>∅,op:=fun _=>∅,one:=fun _ _=>0,
       meas:=fun _=>MeasurableSet.empty,
       im_meas:=fun _=>by simp,disj:=fun _ _ _=>by simp,
       union:=by simp,inj:=fun _=>injOn_empty _,
       open_chart:=fun _=>isOpen_empty,chart_sub:=fun _=>by simp,
       holo:=fun _=>by simp,actual:=fun _ x hx=>False.elim hx,
       grad_actual:=fun _ x hx=>False.elim hx}
    exact ⟨P,fun n=>injOn_empty _,fun n z hz=>False.elim hz⟩
  · letI:Nonempty E:=⟨⟨hNE.choose,hNE.choose_spec⟩⟩
    let U (x:E):=(hLocal x).some
    have hcover:E⊆⋃x:E,(U x).source:=fun x hx=>mem_iUnion.2 ⟨⟨x,hx⟩,(U ⟨x,hx⟩).mem_source⟩
    obtain ⟨f,hf⟩:=(HereditarilyLindelofSpace.isLindelof E).indexed_countable_subcover
      (fun x:E=>(U x).source) (fun x=>(U x).source_open) hcover
    let T (n:ℕ):=(U (f n)).source
    let A (n:ℕ):=disjointed T n∩E
    have hAU:⋃n,A n=E:=by
      dsimp [A]
      rw [←iUnion_inter,iUnion_disjointed]
      exact inter_eq_right.2 hf
    have hSub(n:ℕ):A n⊆(U (f n)).source∩E:=inter_subset_inter (disjointed_subset T n) Subset.rfl
    have hm(n:ℕ):MeasurableSet (A n):=(MeasurableSet.disjointed (fun n=>(U (f n)).source_open.measurableSet) n).inter hE
    have hi(n:ℕ):InjOn G (A n):=(U (f n)).inj.mono fun _ hz=>(hSub n hz).1
    let P:Patches (G:=G) E u gu:=
      {piece:=A,op:=fun n=>(U (f n)).target,one:=fun n=>(U (f n)).one,
       meas:=hm,im_meas:=fun n=>(hm n).image_of_continuousOn_injOn hGc.continuousOn (hi n),
       disj:=fun n j hne=>(disjoint_disjointed T hne).mono inter_subset_left inter_subset_left,
       union:=hAU,inj:=hi,open_chart:=fun n=>(U (f n)).target_open,
       chart_sub:=fun n z hz=>by obtain ⟨x,hx,rfl⟩:=hz;exact (U (f n)).maps (hSub n hx).1,
       holo:=fun n=>(U (f n)).diff,
       actual:=fun n y hy=>(U (f n)).actual y (hSub n hy),
       grad_actual:=fun n y hy=>(U (f n)).grad y (hSub n hy)}
    refine ⟨P,fun n=>(U (f n)).one_inj,fun n z hz=>?_⟩
    exact ((U (f n)).qr z hz).trans (mul_le_mul_of_nonneg_left (le_abs_self _) hκ)
end Countable
end GeneralMultibrot.ActualPrimitiveRealCoordinatePatches
