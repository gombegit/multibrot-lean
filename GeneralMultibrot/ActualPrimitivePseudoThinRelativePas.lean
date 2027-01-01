/- Source-only strengthening of the actual corrected skipped-gap
bridge: the relative homotopy stays in the true thin exterior plus
its literal two endpoints, not the whole regular surface. Thus it
cannot cross another fine island. For a genuinely inside-island
interval we keep the original path; both alternatives yield the
same actual enlarged component with endpoint-fixed paths. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoSkippedUpperBridge
public import GeneralMultibrot.ActualPrimitivePseudoFactorBridge
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Classical unitInterval
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.ActualPrimitivePseudoMarkedTower GeneralMultibrot.ActualPrimitivePseudoMarkedCover
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.PrimitivePhysicalCyclicScale
open GeneralMultibrot.ActualPrimitivePseudoPreparedSource GeneralMultibrot.ActualPrimitivePseudoPreparedFineFill
open GeneralMultibrot.ActualPrimitivePseudoPreparedIslandClamp GeneralMultibrot.ActualPrimitivePseudoSkippedUpperBridge
open GeneralMultibrot.ActualPrimitiveThinCollarHomeomorph GeneralMultibrot.ActualPrimitiveThinSystem
open GeneralMultibrot.ActualPrimitivePhysicalGapPaths GeneralMultibrot.ActualPrimitiveTrivialGapCompression
open GeneralMultibrot.PrimitiveProperHomotopyTails GeneralMultibrot.PrimitiveQuantitative GeneralMultibrot.RouteArcCount
open GeneralMultibrot.ActualPrimitivePseudoThinFactorSurface
open GeneralMultibrot.ActualPrimitivePseudoBaseMonodromy
open GeneralMultibrot.ActualPrimitivePhysicalCollarClamp
namespace GeneralMultibrot.ActualPrimitivePseudoThinRelativePas
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1700000
local notation "I₀"=>unitInterval
variable {d p τ:ℕ}[NeZero p]{c:ℂ}{φ:ℂ≃ₜℂ}{hd:2≤d}{U:Set ℂ}{K:Fin p→Set ℂ}{C:PhysicalHoles U K}
variable {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}{H:Sys (physicalDomain U K) (physicalF U K) P h}
variable {m:ℕ}{a:Fin m→Arc P h}{D:MeasuredCanonicalFamily H a}
variable {κ Λ w Wout Cerr:ℝ}{A:Arcs p κ w Wout Cerr}{b:A.Arc→Arc P h}
variable {hneq:∀α β,α≠β→¬(b α).Eqv (b β)}
variable (Q:PseudoPrepared (τ:=τ) (c:=c) (φ:=φ) (Λ:=Λ) hd C H D A b hneq)
local notation "N₀"=>τ*p
local notation "F₀"=>(criticalIter d c∘φ)^[N₀]
local notation "X₀"=>GeneralMultibrot.ActualPrimitivePseudoMarkedCover.X (τ:=τ) Q.O.outer
local notation "E₀"=>GeneralMultibrot.ActualPrimitivePseudoMarkedCover.E (τ:=τ) Q.O.outer
local notation "π₀"=>π (τ:=τ) Q.O.outer
local notation "hp₀"=>covered (τ:=τ) Q.O.outer hd
local notation "Uₙ"=>F₀ ⁻¹' U
local notation "Yₙ"=>sourceExterior Q

/-- Literal thin source lies above the complement of EVERY closed
fine phase. This is the exact physical source equality in Prepared. -/
theorem actual_thin_exterior_no_closed_fine {z:ℂ}(hz:z∈Yₙ)(i:ZMod p):F₀ z∉closure (Q.M.B i):=by
  change z∈physicalDomain Uₙ (fun j:Fin Q.q₀=>closure (Q.e j).val) at hz
  rw [Q.he] at hz
  have hV:F₀ z∈trimmed H Q.L Q.r:=hz
  rw [Q.hV] at hV
  exact fun hi=>hV.2 (mem_iUnion.2 ⟨i,hi⟩)

/-- The two genuine endpoint values cannot be in an open fine phase:
they are limits of the actual thin gap, and the complement of every
open fine phase is closed. No boundary local connectivity is used. -/
theorem actual_thin_gap_endpoints_no_open (γ:C(I₀,ℂ))
    (hγ:∀t:I₀,t≠0→t≠1→γ t∈Yₙ)(i:ZMod p):
    F₀ (γ 0)∉Q.M.B i∧F₀ (γ 1)∉Q.M.B i:=by
  let S:Set I₀:={t|F₀ (γ t)∉Q.M.B i}
  have hS:IsClosed S:=(Q.M.Bopen i).isClosed_compl.preimage
    (Q.smoothF.continuous.comp γ.continuous)
  have hInt:Ioo (0:I₀) 1⊆S:=by
    intro t ht
    exact fun hz=>actual_thin_exterior_no_closed_fine Q (hγ t ht.1.ne' ht.2.ne) i (subset_closure hz)
  have hCl:=closure_minimal hInt hS
  have h0:(0:I₀)∈closure (Ioo (0:I₀) 1):=by rw [closure_Ioo (by norm_num:(0:I₀)≠1)];simp
  have h1:(1:I₀)∈closure (Ioo (0:I₀) 1):=by rw [closure_Ioo (by norm_num:(0:I₀)≠1)];simp
  exact ⟨hCl h0,hCl h1⟩

variable (j:Fin Q.q₀)(R:ℝ)
local notation "i₀"=>ov (Q.e j)
local notation "V₀"=>fill (K:=K) (P:=P) (phase i₀) R
variable (hlo:Q.r (some (phase (ov (Q.e j))))<R)(hhi:R<Q.L.k (some (phase (ov (Q.e j)))))

include hlo hhi in
/-- Same actual proper-trivial contraction as the existing bridge,
but complete it in the smaller physical thin-set plus the two
literal endpoints. The output retains the exact allowed set. -/
theorem actual_trivial_gap_relative_thin (Ex:EndExhaustion (U:=U) (K:=K) P h)
    (γ:C(I₀,ℂ))(hγ:∀t:I₀,t≠0→t≠1→γ t∈Yₙ)
    (hstart:γ 0∈closure (Q.e j).val)(hfinish:γ 1∈closure (Q.e j).val)
    (hReg:γ 0∈E₀∧γ 1∈E₀)(hTriv:PTriv (gapPath γ hγ)):
    ∃B:C(I₀×I₀,E₀),
      (∀t,(B (0,t):ℂ)=γ t)∧(∀s,B (s,0)=B (0,0)∧B (s,1)=B (0,1))∧
      (∀s t,(B (s,t):ℂ)∈Yₙ∪{γ 0,γ 1})∧∀t,F₀ (B (1,t):ℂ)∈V₀:=by
  obtain ⟨L,hL⟩:=actual_source_low_into_large Q j R hlo hhi Ex
  have hS:γ 0∈endBoundary Uₙ (fun k:Fin Q.q₀=>closure (Q.e k).val) (some j):=hstart
  have hF:γ 1∈endBoundary Uₙ (fun k:Fin Q.q₀=>closure (Q.e k).val) (some j):=hfinish
  obtain ⟨hStart,hFinish⟩:=actual_gap_low_tails Q.Es γ hγ (some j) (some j) hS hF
  obtain ⟨_,G,hG,hG0,hG1,hLo,hHi⟩:=actual_trivial_contraction Q.Hs L (gapPath γ hγ) (some j) (some j)
    (hStart (L.k _) (L.pos _)) (hFinish (L.k _) (L.pos _)) hTriv
  obtain ⟨s,hs,hS⟩:=hLo
  obtain ⟨t,ht,hT⟩:=hHi
  let V:=F₀ ⁻¹' V₀
  let X:=Yₙ∪{γ 0,γ 1}
  have hXE:X⊆E₀:=by
    intro z hz
    rcases hz with hz|hz
    · exact actual_source_exterior_regular Q hz
    · simp only [mem_insert_iff,mem_singleton_iff] at hz
      rcases hz with rfl|rfl
      · exact hReg.1
      · exact hReg.2
  have hInto(z:Yₙ)(hz:z∈O Q.Hs L (some j)):(z:ℂ)∈V:=hL z hz
  obtain ⟨B,hBX,hB0,hEnd,hB1⟩:=actual_complete_gap_cutoff_homotopy
    (show Yₙ⊆X from subset_union_left) γ hγ
    ⟨Or.inr (by simp),Or.inr (by simp)⟩
    ⟨actual_source_mark_inside_large Q j R hlo hstart,actual_source_mark_inside_large Q j R hlo hfinish⟩
    G hG.continuous hG0 (fun u=>hInto _ (hG1 u)) s t hs ht
    (fun a b hb=>hInto _ (hS a b hb)) (fun a b hb=>hInto _ (hT a b hb))
  let B':C(I₀×I₀,E₀):=⟨fun z=>⟨B z,hXE (hBX z.1 z.2)⟩,B.continuous.subtype_mk _⟩
  refine ⟨B',hB0,?_,hBX,fun t=>hB1 t⟩
  intro u
  exact ⟨Subtype.ext ((hEnd u).1.trans ((hEnd 0).1).symm),Subtype.ext ((hEnd u).2.trans ((hEnd 0).2).symm)⟩

include hlo hhi in
/-- A genuine inside-hole interval or proper-trivial excursion
has actual upper endpoint-fixed homotopy, with final path in one
literal enlarged component. Throughout the homotopy a point lies
in that component or outside *all* open fine phases; every point of
the original path lies in that same component or outside *all*
closed fine phases. This is the precise avoidance needed by Pas.gap
and Wk.pass, not merely an endpoint component equality. -/
theorem actual_local_skipped_relative_upper (Ex:EndExhaustion (U:=U) (K:=K) P h)
    {S:Type*}[TopologicalSpace S]{G:S→X₀}(hG:IsCoveringMap G)
    (F:S→E₀)(hF:Continuous F)(hComp:∀z,π₀ (F z)=G z)
    (Γ:C(I₀,S))(γ:C(I₀,ℂ))(hEq:∀t,(F (Γ t):ℂ)=γ t)
    (hstart:γ 0∈closure (Q.e j).val)(hfinish:γ 1∈closure (Q.e j).val)
    (hAlternative:(∀t:I₀,γ t∈closure (Q.e j).val)∨
      ∃hγ:∀t:I₀,t≠0→t≠1→γ t∈Yₙ,PTriv (gapPath γ hγ)):
    let B:=connectedComponentIn (G ⁻¹' large Q i₀ R) (Γ 0)
    ∃W:C(I₀×I₀,S),
      (∀t,W (0,t)=Γ t)∧(∀s,W (s,0)=Γ 0∧W (s,1)=Γ 1)∧
      (∀t,W (1,t)∈B)∧
      (∀s t,W (s,t)∈B∨∀i:ZMod p,(G (W (s,t)):ℂ)∉Q.M.B i)∧
      ∀t,Γ t∈B∨∀i:ZMod p,(G (Γ t):ℂ)∉closure (Q.M.B i):=by
  intro B
  have hEqG(z:S):(G z:ℂ)=F₀ (F z:ℂ):=(congrArg Subtype.val (hComp z)).symm
  have hIn0:Γ 0∈G ⁻¹' large Q i₀ R:=by
    change G (Γ 0)∈large Q i₀ R
    change (G (Γ 0):ℂ)∈V₀
    rw [hEqG,hEq]
    exact actual_source_mark_inside_large Q j R hlo hstart
  have h0:Γ 0∈B:=mem_connectedComponentIn hIn0
  rcases hAlternative with hStay|⟨hγ,hTriv⟩
  · have hRange:range Γ⊆G ⁻¹' large Q i₀ R:=by
      rintro _ ⟨t,rfl⟩
      change (G (Γ t):ℂ)∈V₀
      rw [hEqG,hEq]
      exact actual_source_mark_inside_large Q j R hlo (hStay t)
    have hI(t:I₀):Γ t∈B:=
      (isPreconnected_range Γ.continuous).subset_connectedComponentIn (mem_range_self 0) hRange (mem_range_self t)
    exact ⟨⟨fun z=>Γ z.2,Γ.continuous.comp continuous_snd⟩,fun _=>rfl,fun _=>⟨rfl,rfl⟩,
      hI,fun _ t=>Or.inl (hI t),fun t=>Or.inl (hI t)⟩
  · have hReg:γ 0∈E₀∧γ 1∈E₀:=⟨hEq 0 ▸ (F (Γ 0)).property,hEq 1 ▸ (F (Γ 1)).property⟩
    obtain ⟨L,hL0,hEnds,hThin,hL1⟩:=actual_trivial_gap_relative_thin Q j R hlo hhi Ex γ hγ hstart hfinish hReg hTriv
    have hInit(t:I₀):L (0,t)=F (Γ t):=Subtype.ext ((hL0 t).trans (hEq t).symm)
    obtain ⟨W,hW,hW0,hFix⟩:=
      GeneralMultibrot.ActualPrimitivePseudoFactorBridge.actual_factor_relative_homotopy
        hp₀ hG hF hComp Γ L hInit hEnds
    have hRange:range (fun t:I₀=>W (1,t))⊆G ⁻¹' large Q i₀ R:=by
      rintro _ ⟨t,rfl⟩
      change (G (W (1,t)):ℂ)∈V₀
      rw [hEqG,hW]
      exact hL1 t
    have hI(t:I₀):W (1,t)∈B:=
      (isPreconnected_range (W.continuous.comp (continuous_const.prodMk continuous_id))).subset_connectedComponentIn
        ⟨0,(hFix 1).1⟩ hRange (mem_range_self t)
    have h1:Γ 1∈B:=by rw [←(hFix 1).2];exact hI 1
    refine ⟨W,hW0,hFix,hI,fun s t=>Or.inr ?_,?_⟩
    · intro i
      rw [hEqG,hW]
      have hM:=hThin s t
      rcases hM with hz|he
      · exact fun hi=>actual_thin_exterior_no_closed_fine Q hz i (subset_closure hi)
      · simp only [mem_insert_iff,mem_singleton_iff] at he
        rcases he with he|he
        · rw [he];exact (actual_thin_gap_endpoints_no_open Q γ hγ i).1
        · rw [he];exact (actual_thin_gap_endpoints_no_open Q γ hγ i).2
    · intro t
      rcases eq_or_ne t 0 with rfl|ht
      · exact Or.inl h0
      rcases eq_or_ne t 1 with rfl|ht'
      · exact Or.inl h1
      · exact Or.inr fun i=>by rw [hEqG,hEq];exact actual_thin_exterior_no_closed_fine Q (hγ t ht ht') i

end GeneralMultibrot.ActualPrimitivePseudoThinRelativePas
