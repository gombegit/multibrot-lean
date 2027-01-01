/- Source-only corrected-map integration. The same open prefix L
   of the same physical leaf is used throughout. No recanonicalized
   segment or independent path-class representative is introduced. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoThinRelativePas
public import GeneralMultibrot.ActualPrimitivePseudoRawUpperChain
public import GeneralMultibrot.ActualPrimitivePseudoActualFrameArchRim
public import GeneralMultibrot.ActualPrimitiveFiniteRelativeCut
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Classical unitInterval
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.ActualPrimitivePseudoMarkedTower GeneralMultibrot.ActualPrimitivePseudoMarkedCover
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.PrimitivePhysicalCyclicScale
open GeneralMultibrot.ActualPrimitivePseudoPreparedSource GeneralMultibrot.ActualPrimitivePseudoPreparedPrefixLift
open GeneralMultibrot.ActualPrimitivePseudoPreparedIslandClamp
open GeneralMultibrot.ActualPrimitivePseudoRawUpperChain GeneralMultibrot.ActualPrimitivePseudoThinRelativePas
open GeneralMultibrot.ActualPrimitivePseudoActualArch GeneralMultibrot.ActualPrimitivePseudoPreparedFineFill
open GeneralMultibrot.ActualPrimitivePseudoThinFactorSurface
open GeneralMultibrot.ActualPrimitivePhysicalGapPaths GeneralMultibrot.ActualPrimitiveRetainedPrefixRegular
open GeneralMultibrot.ActualPrimitiveCertifiedPhysicalWalk GeneralMultibrot.ActualPrimitiveRetainedPhysicalWalk
open GeneralMultibrot.ActualPrimitiveFiniteRelativeCut GeneralMultibrot.ActualPrimitivePhysicalBlockConc
open GeneralMultibrot.PrimitiveProperHomotopyTails GeneralMultibrot.PrimitiveQuantitative
open GeneralMultibrot.ActualPrimitiveCycleIndex
open GeneralMultibrot.ActualPrimitivePseudoBaseMonodromy GeneralMultibrot.RouteArcCount
namespace GeneralMultibrot.ActualPrimitivePseudoRetainedGapPasPass
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 6000000
local notation "I₀" => unitInterval
variable {d p τ:ℕ}[NeZero p]{c:ℂ}{φ:ℂ≃ₜℂ}{hd:2≤d}{U:Set ℂ}{K:Fin p→Set ℂ}{C:PhysicalHoles U K}
variable {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}{H:Sys (physicalDomain U K) (physicalF U K) P h}
variable {m:ℕ}{a:Fin m→Arc P h}{D:MeasuredCanonicalFamily H a}
variable {κ Λ w Wout Cerr:ℝ}{A:Arcs p κ w Wout Cerr}{b:A.Arc→Arc P h}
variable {hneq:∀α β,α≠β→¬(b α).Eqv (b β)}
variable (Q:PseudoPrepared (τ:=τ) (c:=c) (φ:=φ) (Λ:=Λ) hd C H D A b hneq)
local notation "X₀"=>GeneralMultibrot.ActualPrimitivePseudoMarkedCover.X (τ:=τ) Q.O.outer
local notation "E₀"=>GeneralMultibrot.ActualPrimitivePseudoMarkedCover.E (τ:=τ) Q.O.outer
local notation "π₀"=>π (τ:=τ) Q.O.outer
local notation "D₀"=>fun i:ZMod p=>small Q i
local notation "B₀"=>fun i:ZMod p=>large Q i (GeneralMultibrot.ActualPrimitivePseudoRawUpperChain.Rbig Q i)
variable (Ex:EndExhaustion (U:=U) (K:=K) P h)
variable {Y:Type}[TopologicalSpace Y][T2Space Y] [LocallyPathConnectedSpace ↥(GeneralMultibrot.ActualPrimitivePseudoMarkedCover.X (τ:=τ) Q.O.outer)]
variable {G:Y→(GeneralMultibrot.ActualPrimitivePseudoMarkedCover.X (τ:=τ) Q.O.outer)}
  (hG:IsCoveringMap G)
local notation "J₀"=>Island (G:=G) D₀

/-- Closed fine marks in their very same enlarged prepared collar. -/
theorem same_mark_closure(i:ZMod p):closure (D₀ i)⊆B₀ i:=by
  intro x hx
  apply actual_closed_fine_in_large Q i (GeneralMultibrot.ActualPrimitivePseudoRawUpperChain.Rbig Q i) (GeneralMultibrot.ActualPrimitivePseudoRawUpperChain.Rbig_bounds Q i).1 (GeneralMultibrot.ActualPrimitivePseudoRawUpperChain.Rbig_bounds Q i).2
  have hsub: D₀ i ⊆ Subtype.val ⁻¹' closure (Q.M.B i):=fun z hz=>subset_closure hz
  exact closure_minimal hsub (isClosed_closure.preimage continuous_subtype_val) hx

include Q Ex hG in
theorem same_mark_reflect(i:ZMod p)(x y:Y)(hx:G x∈D₀ i)(hy:G y∈D₀ i)
    (hxy:y∈connectedComponentIn (G ⁻¹' B₀ i) x):y∈connectedComponentIn (G ⁻¹' D₀ i) x:=
  (GeneralMultibrot.ActualPrimitivePseudoPreparedIslandClamp.actual_prepared_island_components Q i (GeneralMultibrot.ActualPrimitivePseudoRawUpperChain.Rbig Q i) (GeneralMultibrot.ActualPrimitivePseudoRawUpperChain.Rbig_bounds Q i).1 (GeneralMultibrot.ActualPrimitivePseudoRawUpperChain.Rbig_bounds Q i).2 Ex (G:=G) hG).1
    x y hx hy hxy

include Q Ex hG in
theorem same_mark_meets(i:ZMod p)(x:Y)(hx:G x∈B₀ i):
    ∃y:Y,G y∈D₀ i∧y∈connectedComponentIn (G ⁻¹' B₀ i) x:=
  (GeneralMultibrot.ActualPrimitivePseudoPreparedIslandClamp.actual_prepared_island_components Q i (GeneralMultibrot.ActualPrimitivePseudoRawUpperChain.Rbig Q i) (GeneralMultibrot.ActualPrimitivePseudoRawUpperChain.Rbig_bounds Q i).1 (GeneralMultibrot.ActualPrimitivePseudoRawUpperChain.Rbig_bounds Q i).2 Ex (G:=G) hG).2 x hx

theorem same_mark_disjoint:Pairwise (Disjoint on B₀):=by
  exact GeneralMultibrot.ActualPrimitivePseudoActualEnlargedClosure.actual_large_physical_disj
    (τ:=τ) Q.O.outer C H Q.L (fun j:Fin p=>(Q.r (some j)+Q.L.k (some j))/2)
    (fun j=>by
      have hh:Q.r (some j)<Q.L.k (some j):=
        (Q.hr (some j)).2.trans (half_lt_self (Q.L.pos (some j)))
      linarith)

variable (hFin : Finite (Island (G:=G) (fun i : ZMod p => small Q i)))
/-- This is the actual fine punctured arch at the same midpoint
radius as the frame construction, with W=univ. -/
def fineArch:GeneralMultibrot.RouteOrder.Arch Y J₀:=
  GeneralMultibrot.ActualPrimitivePseudoActualArch.arch hG D₀ B₀ (fun i=>(Q.M.Bopen i).preimage continuous_subtype_val)
    (fun i=>actual_large_open Q i (GeneralMultibrot.ActualPrimitivePseudoRawUpperChain.Rbig Q i) (GeneralMultibrot.ActualPrimitivePseudoRawUpperChain.Rbig_bounds Q i).1 (GeneralMultibrot.ActualPrimitivePseudoRawUpperChain.Rbig_bounds Q i).2 Ex)
    (same_mark_closure Q)
    (same_mark_reflect Q Ex hG)
    (same_mark_disjoint Q) hFin

/-- The enlarged neighborhood of this exact fine label is contained
in the filled surface allowing only this label, not any other one. -/
theorem same_big_filled(Jsel:J₀):bigIsland D₀ B₀ Jsel⊆(fineArch Q Ex hG hFin).S {Jsel}:=by
  intro z hz
  apply (fineArch Q Ex hG hFin).mem_S.2
  refine ⟨mem_univ z,?_⟩
  intro J hJ hIn
  have hJclosed:z∈closure J.2.val:=subset_closure (show z∈J.2.val from hIn)
  have hJB:z∈bigIsland D₀ B₀ J:=
    ((actual_isle_closed_relation hG D₀ B₀ J
      (fun i=>actual_large_open Q i (GeneralMultibrot.ActualPrimitivePseudoRawUpperChain.Rbig Q i) (GeneralMultibrot.ActualPrimitivePseudoRawUpperChain.Rbig_bounds Q i).1 (GeneralMultibrot.ActualPrimitivePseudoRawUpperChain.Rbig_bounds Q i).2 Ex)
      (same_mark_closure Q) (same_mark_reflect Q Ex hG)).le hJclosed).1
  have he:=actual_big_isl_disj D₀ B₀ (same_mark_closure Q) (same_mark_reflect Q Ex hG)
    (same_mark_disjoint Q) Jsel J hz hJB
  exact hJ (by rw [he];simp)

 theorem same_open_avoid(Jsel:J₀){z:Y}(hz:z∈bigIsland D₀ B₀ Jsel∨∀i:ZMod p,(G z:ℂ)∉Q.M.B i):
    z∈(fineArch Q Ex hG hFin).S {Jsel}:=by
  rcases hz with hb|ho
  · exact same_big_filled Q Ex hG hFin Jsel hb
  · apply (fineArch Q Ex hG hFin).mem_S.2
    refine ⟨mem_univ z,fun J _ hJ=>?_⟩
    have hzJ:z∈J.2.val:=hJ
    rw [point_component] at hzJ
    exact ho J.1 (connectedComponentIn_subset (G ⁻¹' small Q J.1) _ hzJ)

 theorem same_closed_pass(Jsel:J₀){z:Y}
    (hz:z∈bigIsland D₀ B₀ Jsel∨∀i:ZMod p,(G z:ℂ)∉closure (Q.M.B i))
    (J:J₀)(hJ:z∈(fineArch Q Ex hG hFin).isle J):Jsel=J:=by
  have hClz:= (actual_isle_closed_relation hG D₀ B₀ J
    (fun i=>actual_large_open Q i (GeneralMultibrot.ActualPrimitivePseudoRawUpperChain.Rbig Q i) (GeneralMultibrot.ActualPrimitivePseudoRawUpperChain.Rbig_bounds Q i).1 (GeneralMultibrot.ActualPrimitivePseudoRawUpperChain.Rbig_bounds Q i).2 Ex)
    (same_mark_closure Q) (same_mark_reflect Q Ex hG)).le
      (show z∈closure J.2.val from hJ)
  rcases hz with hb|ho
  · exact actual_big_isl_disj D₀ B₀ (same_mark_closure Q) (same_mark_reflect Q Ex hG)
      (same_mark_disjoint Q) Jsel J hb hClz.1
  · exact False.elim (ho J.1 (closure_minimal
      (show D₀ J.1⊆Subtype.val ⁻¹' closure (Q.M.B J.1) from fun _ h=>subset_closure h)
      (isClosed_closure.preimage continuous_subtype_val) hClz.2))

variable (F:Y→(GeneralMultibrot.ActualPrimitivePseudoMarkedCover.E (τ:=τ) Q.O.outer))
  (hF:Continuous F)(hComp:∀z,π (τ:=τ) Q.O.outer (F z)=G z)

include hF hComp in
/-- One local skipped physical interval feeds a genuine fixed endpoint
Hom in the very same fine-filled surface. There is no equality-only
shortcut: we retain the avoidance of all fine closed islands for
every parameter of the original interval. -/
theorem local_skipped_cut_to_Pas (Jsel:J₀)(j:Fin Q.q₀)(hPhase:Jsel.1=ov (Q.e j))
    (Γ:C(I₀,Y))(γ:C(I₀,ℂ))(hEq:∀s,(F (Γ s):ℂ)=γ s)
    (hStart:γ 0∈closure (Q.e j).val)(hFinish:γ 1∈closure (Q.e j).val)
    (hAlt:(∀s:I₀,γ s∈closure (Q.e j).val)∨
      ∃hγ:∀s:I₀,s≠0→s≠1→γ s∈sourceExterior Q,PTriv (gapPath γ hγ))
    (hInitial:Γ 0∈bigIsland D₀ B₀ Jsel):
    ∃v:C(I₀,Y),(∀s,v s∈bigIsland D₀ B₀ Jsel)∧
      GeneralMultibrot.RouteOrder.Hom ((fineArch Q Ex hG hFin).S {Jsel}) ({Γ 0}:Set Y) ({Γ 1}:Set Y) Γ v∧
      ∀s J,Γ s∈(fineArch Q Ex hG hFin).isle J→Jsel=J:=by
  obtain ⟨W,hW0,hFix,hFinal,hAvoid,hOriginal⟩:=
    actual_local_skipped_relative_upper Q j (GeneralMultibrot.ActualPrimitivePseudoRawUpperChain.Rbig Q (ov (Q.e j)))
      (GeneralMultibrot.ActualPrimitivePseudoRawUpperChain.Rbig_bounds Q _).1 (GeneralMultibrot.ActualPrimitivePseudoRawUpperChain.Rbig_bounds Q _).2 Ex hG F hF hComp Γ γ hEq hStart hFinish hAlt
  have hBig:connectedComponentIn (G ⁻¹' large Q (ov (Q.e j)) (GeneralMultibrot.ActualPrimitivePseudoRawUpperChain.Rbig Q (ov (Q.e j)))) (Γ 0)
      =bigIsland D₀ B₀ Jsel:=by
    rw [←hPhase]
    exact (connectedComponentIn_eq hInitial).symm
  let v:C(I₀,Y):=⟨fun s=>W (1,s),W.continuous.comp (continuous_const.prodMk continuous_id)⟩
  refine ⟨v,fun s=>hBig ▸ hFinal s,?_,fun s J hJ=>same_closed_pass Q Ex hG hFin Jsel (by simpa only [hBig] using hOriginal s) J hJ⟩
  have hH:=GeneralMultibrot.RouteOrder.Hom.of_map (S:=(fineArch Q Ex hG hFin).S {Jsel}) (B:=({Γ 0}:Set Y)) (B':=({Γ 1}:Set Y))
    W.continuous (fun z=>same_open_avoid Q Ex hG hFin Jsel (by simpa only [hBig] using hAvoid z.1 z.2))
    (fun s=>by simpa only [mem_singleton_iff] using (hFix s).1)
    (fun s=>by simpa only [mem_singleton_iff] using (hFix s).2)
  have he:(fun s:I₀=>W (0,s))=(Γ:I₀→Y):=funext hW0
  rw [he] at hH
  exact hH


variable (ℓ:Q.W.data.Leaf)
local notation "T₀"=>Ioo (0:ℝ) (stop Q ℓ)
variable (L:ContinuousMap ↥(Ioo (0:ℝ) (stop Q ℓ)) Y)
variable (hL:∀t:Ioo (0:ℝ) (stop Q ℓ),F (L t)=prefixMap Q ℓ t)
variable (g:ℝ→Y)(hg:∀t:Ioo (0:ℝ) (stop Q ℓ),g t.val=L t)

include hF hComp hL hg in
/-- One literal raw piece, with no choice of a new upper lift.
The source is exactly the certified affine interval. -/
theorem raw_skipped_cut_to_Pas (Jsel:J₀)(j:Fin Q.q₀)(hPhase:Jsel.1=ov (Q.e j))
    (k:Fin (Q.W.cert ℓ).N)(hk:k.val<(rawStop (Q.W.cert ℓ):ℕ))
    (hSkip:k∉range (Q.W.cert ℓ).ix)(hj:(Q.W.cert ℓ).label k=some j)
    (hInitial:g ((Q.W.cert ℓ).t k)∈bigIsland D₀ B₀ Jsel):
    ∃v:C(I₀,Y),(∀s,v s∈bigIsland D₀ B₀ Jsel)∧
      GeneralMultibrot.RouteOrder.Hom ((fineArch Q Ex hG hFin).S {Jsel})
        ({g ((Q.W.cert ℓ).t k)}:Set Y) ({g ((Q.W.cert ℓ).t (k.val+1))}:Set Y)
        (GeneralMultibrot.RouteOrder.cut g ((Q.W.cert ℓ).t k) ((Q.W.cert ℓ).t (k.val+1))) v∧
      ∀s J,GeneralMultibrot.RouteOrder.cut g ((Q.W.cert ℓ).t k) ((Q.W.cert ℓ).t (k.val+1)) s∈(fineArch Q Ex hG hFin).isle J→Jsel=J:=by
  let Cw:=Q.W.cert ℓ
  let Γ:C(I₀,Y):=⟨fun s=>L (gapTime Q ℓ k hk s),L.continuous.comp (gapTime_cont Q ℓ k hk)⟩
  let γ:C(I₀,ℂ):=⟨fun s=>(F (Γ s):ℂ),continuous_subtype_val.comp (hF.comp Γ.continuous)⟩
  have heq: (Γ:I₀→Y)=GeneralMultibrot.RouteOrder.cut g (Cw.t k) (Cw.t (k.val+1)):=by
    funext s
    change L (gapTime Q ℓ k hk s)=g ((gapTime Q ℓ k hk s).val)
    exact (hg _).symm
  have hγ(s:I₀):γ s=Q.W.data.g ℓ (Cw.t k+(s:ℝ)*(Cw.t (k.val+1)-Cw.t k)):=by
    change (F (L (gapTime Q ℓ k hk s)):ℂ)=_
    rw [hL]
    rfl
  have h0:Γ 0=g (Cw.t k):=by
    rw [show Γ 0=_ from congrFun heq 0]
    simp [GeneralMultibrot.RouteOrder.cut]
  have h1:Γ 1=g (Cw.t (k.val+1)):=by
    rw [show Γ 1=_ from congrFun heq 1]
    simp [GeneralMultibrot.RouteOrder.cut]
    <;> ring
  obtain ⟨hSame,hAlternative⟩:=Cw.skipped k hk hSkip
  have hj':Cw.label (k.val+1)=some j:=hSame.symm.trans hj
  have hS:γ 0∈closure (Q.e j).val:=by
    have he:γ 0=Q.W.data.g ℓ (Cw.t k):=by simpa using hγ 0
    rw [he]
    have ht:=Cw.contact k k.isLt.le
    rw [hj,Q.W.hA] at ht
    exact ht
  have hE:γ 1∈closure (Q.e j).val:=by
    have he:γ 1=Q.W.data.g ℓ (Cw.t (k.val+1)):=by
      rw [hγ]
      simp
      <;> ring
    rw [he]
    have ht:=Cw.contact (k.val+1) k.isLt
    rw [hj',Q.W.hA] at ht
    exact ht
  have hAlt:(∀s:I₀,γ s∈closure (Q.e j).val)∨
      ∃hγ:∀s:I₀,s≠0→s≠1→γ s∈sourceExterior Q,PTriv (gapPath γ hγ):=by
    rcases hAlternative with hStay|⟨γ',hEq,hInner,hStart,hFinish,hPr,hTriv⟩
    · left
      intro s
      rw [hγ]
      have hChron:Cw.t k<Cw.t (k.val+1):=Cw.ordered k.isLt.le k.isLt (by omega)
      have ht:Cw.t k+(s:ℝ)*(Cw.t (k.val+1)-Cw.t k)∈Icc (Cw.t k) (Cw.t (k.val+1)):=by
        constructor <;> nlinarith [mul_nonneg s.property.1 (sub_nonneg.2 hChron.le),
          mul_le_mul_of_nonneg_right s.property.2 (sub_nonneg.2 hChron.le)]
      have hm:=hStay ht
      rw [hj,Q.W.hA] at hm
      exact hm
    · have he:γ'=γ:=ContinuousMap.ext (fun s=>(hEq s).trans (hγ s).symm)
      subst γ'
      exact Or.inr ⟨hInner,hTriv⟩
  obtain ⟨v,hV,hHom,hPass⟩:=local_skipped_cut_to_Pas Q Ex hG hFin F hF hComp Jsel j hPhase
    Γ γ (fun _=>rfl) hS hE hAlt (h0.symm ▸ hInitial)
  rw [h0,h1,heq] at hHom
  exact ⟨v,hV,hHom,fun s J hJ=>hPass s J ((congrFun heq s).symm ▸ hJ)⟩

include hg hL hF hComp in
/-- Whole actual gap between consecutive retained edges.
The exact fine label from the initial contact remains the label
through every skipped raw contact. Both the pass condition and the
fixed-endpoint Pas homotopy are proved from the same local H_k.
No hypothesis about the whole gap or its homotopy is imposed. -/
theorem actual_consecutive_retained_gap_Pas_pass (j k:Fin (Q.W.cert ℓ).W.n)(hNext:j.val+1=k.val)
    (Jsel:J₀)(hPhase:Jsel.1=ov (Q.e ((Q.W.cert ℓ).W.src k)))
    (hInitial:g ((Q.W.cert ℓ).W.right j)∈bigIsland D₀ B₀ Jsel):
    (∀z∈Icc ((Q.W.cert ℓ).W.right j) ((Q.W.cert ℓ).W.left k),
      ∀J:J₀,g z∈(fineArch Q Ex hG hFin).isle J→Jsel=J)∧
    ∃v:C(I₀,Y),(∀s,v s∈bigIsland D₀ B₀ Jsel)∧
      GeneralMultibrot.RouteOrder.Hom ((fineArch Q Ex hG hFin).S {Jsel}) ({v 0}:Set Y) ({v 1}:Set Y) v
        (GeneralMultibrot.RouteOrder.cut g ((Q.W.cert ℓ).W.right j) ((Q.W.cert ℓ).W.left k)):=by
  let Cw:=Q.W.cert ℓ
  let i:=Cw.W.src k
  let lo:ℕ:=(Cw.ix j).val+1
  let hi:ℕ:=(Cw.ix k).val
  have hJK:j<k:=by change j.val<k.val;omega
  have hlohi:lo≤hi:=by have hh:Cw.ix j<Cw.ix k:=Cw.ixMono hJK;change (Cw.ix j:ℕ)<(Cw.ix k:ℕ) at hh;omega
  have hhiN:hi<Cw.N:=(Cw.ix k).isLt
  have hhiStop:hi≤(rawStop Cw:ℕ):=Cw.ixMono.monotone (show k≤lastIdx Cw from by
    change k.val≤Cw.W.n-1
    have hk : k.val < Cw.W.n := k.isLt
    omega)
  have hSkip(u:ℕ)(hlo:lo≤u)(hhi:u<hi): (⟨u,hhi.trans hhiN⟩:Fin Cw.N)∉range Cw.ix:=by
    rintro ⟨v,hv⟩
    have hv':(Cw.ix v:ℕ)=u:=congrArg Fin.val hv
    have hJV:j<v:=Cw.ixMono.lt_iff_lt.1 (by change (Cw.ix j:ℕ)<(Cw.ix v:ℕ);rw [hv'];omega)
    have hVK:v<k:=Cw.ixMono.lt_iff_lt.1 (by change (Cw.ix v:ℕ)<hi;rw [hv'];exact hhi)
    change j.val<v.val at hJV
    change v.val<k.val at hVK
    omega
  have hStart:Cw.label lo=some i:=(Cw.tgt j).trans (Cw.W.chain j k hNext)
  have hLabel:∀u,lo≤u→u≤hi→Cw.label u=some i:=by
    intro u hu hU
    obtain ⟨a,rfl⟩:=Nat.exists_eq_add_of_le hu
    induction a with
    | zero=>simpa using hStart
    | succ a ih=>
      have ha:lo+a<hi:=by omega
      have hE:=Cw.skipped ⟨lo+a,ha.trans hhiN⟩ (ha.trans_le hhiStop) (hSkip _ (by omega) ha)
      have hh:Cw.label (lo+a)=some i:=ih (by omega) ha.le
      rw [←show lo+a+1=lo+(a+1) by omega,←hE.1]
      exact hh
  let n:=hi-lo
  let t:ℕ→ℝ:=fun u=>Cw.t (lo+u)
  have htn:lo+n=hi:=Nat.add_sub_of_le hlohi
  have hBound(u:ℕ)(hu:u≤n):lo+u≤hi:=by
    calc
      lo+u≤lo+n:=Nat.add_le_add_left hu lo
      _=hi:=htn
  have ht:StrictMonoOn t (Iic n):=by
    intro u hu v hv huv
    exact Cw.ordered (mem_Iic.2 ((hBound u (mem_Iic.1 hu)).trans hhiN.le))
      (mem_Iic.2 ((hBound v (mem_Iic.1 hv)).trans hhiN.le)) (Nat.add_lt_add_left huv lo)
  have ht0:t 0=Cw.W.right j:=by simpa [t,lo] using (Cw.right j).symm
  have ht1:t n=Cw.W.left k:=by
    change Cw.t (lo+n)=Cw.W.left k
    rw [htn]
    exact (Cw.left k).symm
  have hRange:Icc (t 0) (t n)⊆T₀:=by
    intro z hz
    have h0: t 0∈T₀:=by
      change Cw.t (lo+0)∈T₀
      exact (rawTime Q ℓ lo (hlohi.trans hhiStop)).property
    have h1: t n∈T₀:=(rawTime Q ℓ (lo+n) ((hBound n le_rfl).trans hhiStop)).property
    exact ⟨h0.1.trans_le hz.1,hz.2.trans_lt h1.2⟩
  have hCont:ContinuousOn g (Icc (t 0) (t n)):=by
    rw [continuousOn_iff_continuous_domRestrict]
    have hC:Continuous (fun z:↥(Icc (t 0) (t n))=>L ⟨z.val,hRange z.property⟩):=
      L.continuous.comp (continuous_subtype_val.subtype_mk _)
    convert hC using 1
    funext z
    exact hg ⟨z.val,hRange z.property⟩
  have hBig0:g (t 0)∈bigIsland D₀ B₀ Jsel:=ht0.symm ▸ hInitial
  have hBigAll (u:ℕ)(hu:u≤n):g (t u)∈bigIsland D₀ B₀ Jsel:=by
    induction u with
    | zero=>exact hBig0
    | succ u ih=>
      have hu':u<n:=by omega
      have hua:lo+u<hi:=by omega
      have hU:lo+u≤hi:=hBound u hu'.le
      let v:Fin Cw.N:=⟨lo+u,hua.trans hhiN⟩
      have hb:=ih hu'.le
      have hLbl:Cw.label v=some i:=hLabel _ (Nat.le_add_right _ _) hU
      have hT0:g (Cw.t v)=g (t u):=rfl
      obtain ⟨q,hQ,hHom,hPass⟩:=raw_skipped_cut_to_Pas Q Ex hG hFin F hF hComp ℓ L hL g hg
        Jsel i hPhase v (hua.trans_le hhiStop) (hSkip _ (Nat.le_add_right _ _) hua) hLbl (hT0.symm ▸ hb)
      obtain ⟨B,_,_,_,hf,_,hB1⟩:=hHom.exists_map
      have he:q 1=g (Cw.t (v.val+1)):=(hB1 1).symm.trans (hf 1)
      have he':Cw.t (v.val+1)=t (u+1):=rfl
      rw [←he',←he]
      exact hQ 1
  have hLoc(u:ℕ)(hu:u<n):∃v:C(I₀,Y),(∀s,v s∈bigIsland D₀ B₀ Jsel)∧
      GeneralMultibrot.RouteOrder.Hom ((fineArch Q Ex hG hFin).S {Jsel}) ({g (t u)}:Set Y) ({g (t (u+1))}:Set Y)
        (GeneralMultibrot.RouteOrder.cut g (t u) (t (u+1))) v∧
      ∀s J,GeneralMultibrot.RouteOrder.cut g (t u) (t (u+1)) s∈(fineArch Q Ex hG hFin).isle J→Jsel=J:=by
    have hua:lo+u<hi:=by omega
    let v:Fin Cw.N:=⟨lo+u,hua.trans hhiN⟩
    obtain ⟨v',hv',hHom,hPass⟩:=raw_skipped_cut_to_Pas Q Ex hG hFin F hF hComp ℓ L hL g hg
      Jsel i hPhase v (hua.trans_le hhiStop) (hSkip _ (Nat.le_add_right _ _) hua)
      (hLabel _ (Nat.le_add_right _ _) (hBound u hu.le)) (hBigAll u hu.le)
    exact ⟨v',hv',hHom,hPass⟩
  have hWhole(z:ℝ)(hz:z∈Icc (t 0) (t n)):
      g z∈(fineArch Q Ex hG hFin).S {Jsel}∧(∀J:J₀,g z∈(fineArch Q Ex hG hFin).isle J→Jsel=J):=by
    by_cases hn:n=0
    · have he:z=t 0:=le_antisymm (hn ▸ hz.2) hz.1
      rw [he]
      exact ⟨same_big_filled Q Ex hG hFin Jsel hBig0,
        fun J hJ=>same_closed_pass Q Ex hG hFin Jsel (Or.inl hBig0) J hJ⟩
    have hLast:n-1<n:=by omega
    have hLastEq:n-1+1=n:=by omega
    have hzLast:z∈Icc (t 0) (t (n-1+1)):=by rw [hLastEq];exact hz
    obtain ⟨u,hu,hInt⟩:=consecutive_height_cover t (N:=n) (k:=n-1) ht hLast hzLast
    have hu':u<n:=hu.trans_lt hLast
    obtain ⟨v,hv,hH,hPass⟩:=hLoc u hu'
    obtain ⟨B,_,hBm,_,_,hB0,_⟩:=hH.exists_map
    have hU1:u+1≤n:=hu'
    have hOrd:t u<t (u+1):=ht (mem_Iic.2 hu'.le) (mem_Iic.2 hU1) (Nat.lt_succ_self _)
    let s:=par (t u) (t (u+1)) z
    have he:GeneralMultibrot.RouteOrder.cut g (t u) (t (u+1)) s=g z:=by
      unfold GeneralMultibrot.RouteOrder.cut
      congr 1
      rw [par_val hOrd hInt]
      field_simp [sub_ne_zero.2 hOrd.ne']
      <;> ring
    exact ⟨he ▸ (hB0 s ▸ hBm (0,s)),fun J hj=>hPass s J (he.symm ▸ hj)⟩
  obtain ⟨v,hV,hHom⟩:=actual_finite_relative_cuts g t n ht hCont
    (fun z hz=>(hWhole z hz).1) hBig0 (fun u hu=>by
      obtain ⟨v,hV,hH,_⟩:=hLoc u hu
      exact ⟨v,hV,hH⟩)
  obtain ⟨B,_,_,hB0,hB1,_,hV1⟩:=hHom.exists_map
  have he0:v 0=g (t 0):=(hV1 0).symm.trans (hB0 1)
  have he1:v 1=g (t n):=(hV1 1).symm.trans (hB1 1)
  refine ⟨fun z hz J hJ=>(hWhole z (by simpa only [ht0,ht1] using hz)).2 J hJ,⟨v,hV,?_⟩⟩
  have hHom':GeneralMultibrot.RouteOrder.Hom ((fineArch Q Ex hG hFin).S {Jsel}) ({v 0}:Set Y) ({v 1}:Set Y) v
      (GeneralMultibrot.RouteOrder.cut g (t 0) (t n)):=by
    rw [he0,he1]
    exact hHom.symm
  simpa only [ht0,ht1] using hHom' 


include hL hg hF hComp in
/-- Find the actual fine label without assuming it. Both endpoint
regions and every allowed intermediate visit refer to that label.
If a subsequently identified uSrc or uTgt fine label has the same
contact, disjointness in pass forces this very label. -/
theorem actual_consecutive_retained_gap_exists_label (j k:Fin (Q.W.cert ℓ).W.n)(hNext:j.val+1=k.val):
    ∃Jsel:J₀,Jsel.1=ov (Q.e ((Q.W.cert ℓ).W.src k))∧
      (∀z∈Icc ((Q.W.cert ℓ).W.right j) ((Q.W.cert ℓ).W.left k),
        ∀J:J₀,g z∈(fineArch Q Ex hG hFin).isle J→Jsel=J)∧
      ∃v:C(I₀,Y),(∀s,v s∈bigIsland D₀ B₀ Jsel)∧
        GeneralMultibrot.RouteOrder.Hom ((fineArch Q Ex hG hFin).S {Jsel}) ({v 0}:Set Y) ({v 1}:Set Y) v
          (GeneralMultibrot.RouteOrder.cut g ((Q.W.cert ℓ).W.right j) ((Q.W.cert ℓ).W.left k)):=by
  let Cw:=Q.W.cert ℓ
  let lo:ℕ:=(Cw.ix j).val+1
  let hi:ℕ:=(Cw.ix k).val
  have hlohi:lo≤hi:=by
    have hJK:j<k:=by change j.val<k.val;omega
    have hh:Cw.ix j<Cw.ix k:=Cw.ixMono hJK
    change (Cw.ix j:ℕ)<(Cw.ix k:ℕ) at hh
    omega
  have hhiStop:hi≤(rawStop Cw:ℕ):=Cw.ixMono.monotone (show k≤lastIdx Cw from by
    change k.val≤Cw.W.n-1
    have hk : k.val < Cw.W.n := k.isLt
    omega)
  let j₀:=Cw.W.src k
  have hLabel:Cw.label lo=some j₀:=(Cw.tgt j).trans (Cw.W.chain j k hNext)
  have hBig:=actual_upper_raw_contact_large Q ℓ F hComp L hL lo (hlohi.trans hhiStop) j₀ hLabel
  have hEq:L (rawTime Q ℓ lo (hlohi.trans hhiStop))=g (Cw.W.right j):=by
    rw [Cw.right j]
    exact (hg _).symm
  rw [hEq] at hBig
  obtain ⟨Jsel,hPhase,hInit⟩:=actual_big_isl_exists D₀ B₀ (same_mark_closure Q)
    (same_mark_meets Q Ex hG) hBig
  exact ⟨Jsel,hPhase,actual_consecutive_retained_gap_Pas_pass Q Ex hG hFin F hF hComp ℓ L hL g hg
    j k hNext Jsel hPhase hInit⟩

end GeneralMultibrot.ActualPrimitivePseudoRetainedGapPasPass
