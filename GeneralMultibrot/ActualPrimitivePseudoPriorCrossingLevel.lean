/- Actual original lower levels cut by selected *same top* corrected
fine contours. Reuses the exact prior atlas and broad center buffer.
No Green-potential monotonicity is asserted for corrected F; its
actual one-step outer preimage inclusion suffices. SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoPreparedWithPrior
public import GeneralMultibrot.ActualPrimitivePseudoRegisteredLevel
public import GeneralMultibrot.ActualPrimitivePseudoInverseJordan
public import GeneralMultibrot.ActualPrimitiveRetainedCrossingFamily
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.Jordan.Schoenflies
public import GeneralMultibrot.ActualPlanarLevelArch
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Classical
open GeneralMultibrot
open GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.PrimitiveQuantitative GeneralMultibrot.ActualPrimitiveNearClassPseudoDynamics
open GeneralMultibrot.ActualPrimitivePseudoMarkedTower GeneralMultibrot.ActualPrimitivePseudoMarkedTower.PseudoMarked
open GeneralMultibrot.ActualPrimitivePseudoPreparedSource GeneralMultibrot.ActualPrimitivePseudoPreparedWithPrior
open GeneralMultibrot.ActualPrimitivePseudoJointAtlasBeforeRefinement GeneralMultibrot.ActualPrimitivePseudoOriginalCoreComponents
open GeneralMultibrot.ActualPrimitivePseudoUniformCoreCutoff GeneralMultibrot.ActualPrimitivePseudoRefinement
open GeneralMultibrot.ActualPlanarLevelArch
open GeneralMultibrot.ActualPrimitiveFiniteMarkedPartMap GeneralMultibrot.ActualPrimitivePseudoInverseJordan
open GeneralMultibrot.ActualPrimitiveRegisteredProject GeneralMultibrot.ActualPrimitiveRetainedCrossingFamily
open GeneralMultibrot.ActualPrimitivePhysicalTrimFrame GeneralMultibrot.ActualPrimitivePseudoRegisteredLevel
open GeneralMultibrot.ActualPrimitivePartTowerOldLabels GeneralMultibrot.ActualPrimitiveCycleIndex
open GeneralMultibrot.ActualPrimitiveSpliceHomotopyRecovery (disk broad)
namespace GeneralMultibrot.ActualPrimitivePseudoPriorCrossingLevel
set_option autoImplicit false
set_option maxHeartbeats 6000000
variable {d p τ:ℕ}[NeZero p]{a c:ℂ}{φ:ℂ≃ₜℂ}
local notation "F" => criticalIter d a
local notation "GG" => criticalIter d c∘φ
local notation "N" => τ*p
variable (hd:2≤d){U:Set ℂ}{K:Fin p→Set ℂ}(C:PhysicalHoles U K)
variable {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}(H:Sys (physicalDomain U K) (physicalF U K) P h)
variable {ψ θ:Fin p→ℂ→ℂ}(hExt:∀i,ExteriorPair (K i) (ψ i) (θ i))
variable (hUE:∀i,UniversalEnd (physicalDomain U K) (𝓝ˢ (K i)) (θ i) (P (some i)) (h (some i)))
variable (Ex:EndExhaustion (U:=U) (K:=K) P h)
variable {m:ℕ}{arcs:Fin m→Arc P h}(D:MeasuredCanonicalFamily H arcs)
variable {κ Λ w Wout Cerr:ℝ}(B:Arcs p κ w Wout Cerr)(b:B.Arc→Arc P h)(hneq:∀α β,α≠β→¬(b α).Eqv (b β))
local notation "Kc"=>GeneralMultibrot.CenterPrimitiveConnector.phaseDisks d p a
local notation "Kt" => (⋃ (i : Fin p), K i)
variable (Pc:PartTower (criticalIter d a) (GeneralMultibrot.CenterPrimitiveConnector.phaseDisks d p a))
variable (Qc:PartTower (criticalIter d c ∘ φ) (⋃ (i:Fin p), K i))
variable (MH:MarkedParts (criticalIter d a) (criticalIter d c ∘ φ) (GeneralMultibrot.CenterPrimitiveConnector.phaseDisks d p a) (⋃ (i:Fin p), K i) Pc Qc)
variable (Q:PreparedWithPrior (τ:=τ) (Λ:=Λ) (c:=c) (φ:=φ) hd C H hExt hUE Ex D B b hneq Pc Qc MH)
variable {hd C H hExt hUE Ex D B b hneq Pc Qc MH}
local notation "Prep"=>Q.prep
local notation "Prior"=>Q.prior
local notation "It"=>Fin (N+1)
/-- One actual corrected top fine index for each old label; this is
not the full level-t marked refinement and must not be replaced by it. -/
def oldFine (t:It)(i:Fin (Qc.P t).n):Fin (Prep).q₀:=Q.oldToFine (((Prior).label t).symm i).val
def oldContour (t:It)(i:Fin (Qc.P t).n):Set ℂ:=((Prep).e (oldFine Q t i)).val
theorem oldFine_injective(t:It):Injective (oldFine Q t):=fun _ _ he=>
  ((Prior).label t).symm.injective (Subtype.ext (Q.oldToFine.injective he))
theorem actual_old_label_core(t:It)(i:Fin (Qc.P t).n):
    (Qc.P t).E i=pseudoOriginalCore (τ:=τ) (Q.eold (((Prior).label t).symm i).val):=by
  have he:=(Prior).label_eq t (((Prior).label t).symm i)
  rw[((Prior).label t).apply_symm_apply] at he
  exact he
theorem actual_old_core_positive(t:It)(i:Fin (Qc.P t).n):
    (Qc.P t).E i⊆oldContour Q t i:=by
  intro z hz
  let l:=((Prior).label t).symm i
  have hz':z∈pseudoOriginalCore (τ:=τ) (Q.eold l.val):=actual_old_label_core Q t i ▸ hz
  have hMem:z∈(pseudoRefinedDisk (τ:=τ) (Prep).refinement (Q.eold l.val) z hz' (Prep).chosen).val:=
    mem_connectedComponentIn (core_mem (Prep).refinement (Prep).chosen _ hz'.2)
  -- The saved equality is a closure identity; true Jordan regularity
  -- recovers the interior, not a fictitious extension on core boundaries.
  have hj₁:TauCeti.IsJordanDomain (pseudoRefinedDisk (τ:=τ) (Prep).refinement (Q.eold l.val) z hz' (Prep).chosen).val:=
    actual_pseudo_marked_fine_inverse_jordan (by omega:0<d) ((Prep).T (Prep).chosen)
      (fun i=>by rw[←(Prep).sameFine];exact (Prep).fineJordan i)
      (by rw[←(Prep).sameFine];exact (Prep).fineDisj) _
  have hj₂:TauCeti.IsJordanDomain (oldContour Q t i):=
    actual_pseudo_marked_fine_inverse_jordan (by omega:0<d) (Prep).M (Prep).fineJordan (Prep).fineDisj _
  have hCl:=Q.oldToFine_eq l.val z hz'
  have hInt:=congrArg interior hCl
  change interior (closure (pseudoRefinedDisk (τ:=τ) (Prep).refinement (Q.eold l.val) z hz' (Prep).chosen).val)=interior (closure (oldContour Q t i)) at hInt
  rw [jordan_regular_open hj₁,jordan_regular_open hj₂] at hInt
  exact hInt ▸ hMem

theorem actual_old_contour_buffer(t:It)(i:Fin (Qc.P t).n):
    closure (oldContour Q t i)⊆((Prior).buffer t).V i∧
    closure (oldContour Q t i)⊆((Prior).atlas t).lowPlan.V i:=by
  let l:=((Prior).label t).symm i
  obtain ⟨z,hz⟩:=((actual_pseudo_original_inverse_core (τ:=τ) (Prep).refinement hd (Q.eold l.val)).2.2.2.1).nonempty
  have hcut:=((Prior).cutoff (Prep).chosen Q.after l.val z hz).2 t l.property
  have hEq:=Q.oldToFine_eq l.val z hz
  rw[((Prior).label t).apply_symm_apply] at hcut
  rw[hEq] at hcut
  exact hcut

theorem actual_preimage_nesting {f:ℂ→ℂ}{V:Set ℂ}(hPre:f⁻¹'V⊆V):
    Antitone (fun n:ℕ=>f^[n]⁻¹'V):=by
  apply antitone_nat_of_succ_le
  intro n
  rw[iterate_succ',preimage_comp]
  exact preimage_mono hPre

-- Spell out the map here: a section-variable type must not capture saved local notation.
variable (hPre:(criticalIter d c ∘ φ)⁻¹' U ⊆ U)(hU:TauCeti.IsJordanDomain U)
variable (S:AdmissibleSource d p c)(hp:0<p)
variable {q:ℂ→ℂ}{Z:Set ℂ}(hZ:IsClosed Z)(hZE:Z⊆S.E)
variable (hq:ContDiff ℝ 1 q)(hφ:∀z,φ z=z+q z)(hOff:∀z∉Z,φ z=z)
variable {ε:ℝ}(hε:0≤ε)(hε2:ε<1/2)(hSmall:∀z,‖fderiv ℝ q z‖≤ε)
variable (L:ℕ)(hL:τ≤L)(hκ:((1+ε)^2/(1-2*ε))^L≤κ)

include Q in
theorem actual_phase_orbit(i:ℕ):GG^[i] 0∈Kt:=by
  have hM:GG^[i] 0∈(Prep).M.K (i:ZMod p):=by
    simpa only[zero_add] using (Prep).M.core_iter i 0 (Prep).M.zero
  exact mem_iUnion.2 ⟨phase (i:ZMod p),(Prep).fineCore _ ▸ hM⟩
include hp hZ hZE hq hφ hOff hε hε2 hSmall hL hκ in
def actualLevel(t:It):LevelGeometry (P:=Pc) (Q:=Qc) U κ t.val:=
  actualRegisteredLevel (M:=MH) hd Pc Qc (Prep).M.φ0 (Prep).O.qc U (actual_phase_orbit Q) S hp hZ hZE hq hφ hOff hε hε2 hSmall L t.val
    ((Nat.le_of_lt_succ t.isLt).trans (Nat.mul_le_mul_right p hL)) hκ ((Prior).atlas t) ((Prior).buffer t)
include hPre hU hp hZ hZE hq hφ hOff hε hε2 hSmall hL hκ in
theorem actualCrossingLevel(t:It):
    ∃J:CrossingLevel MH U κ t.val (actualLevel Q S hp hZ hZE hq hφ hOff hε hε2 hSmall L hL hκ t),
      J.W=oldContour Q t∧J.B=centerRadius (Pc:=Pc) (Qc:=Qc) MH t.val ((Prior).buffer t):=by
  let A:=actualLevel Q S hp hZ hZE hq hφ hOff hε hε2 hSmall L hL hκ t
  let W:=oldContour Q t
  let V:=GG^[t.val]⁻¹'U
  let R:=(Prior).buffer t
  have hJ:TauCeti.IsJordanDomain V:=
    actual_pseudo_marked_outer_inverse_jordan hd (Prep).M hU (fun i=>(Prep).fineCore i ▸ C.sub (phase i))
  have hI:V=TauCeti.filledHull (frontier V)\frontier V:=
    hJ.isJordanCurve_frontier.eq_filledHull_sdiff_of_isOpen_of_isBounded hJ.isOpen hJ.isBounded
  obtain ⟨O,_,hO,_⟩:=hJ.isJordanCurve_frontier.exists_homeomorph_image_sphere
  have hOuter:V=O '' ball 0 1:=hI.trans hO.symm
  have hNest : ((criticalIter d c ∘ φ)^[τ*p])⁻¹' U ⊆ V :=
    actual_preimage_nesting (f:=criticalIter d c ∘ φ) (V:=U) hPre
      (show t.val ≤ τ*p from Nat.le_of_lt_succ t.isLt)
  have hWU(i:Fin (Qc.P t.val).n):closure (W i)⊆V:=by
    have hTop : closure (W i) ⊆ ((criticalIter d c ∘ φ)^[τ*p])⁻¹' U :=
      (Prep).Cs.sub (oldFine Q t i)
    exact hTop.trans hNest
  have hWj(i:Fin (Qc.P t.val).n):TauCeti.IsJordanDomain (W i):=
    actual_pseudo_marked_fine_inverse_jordan (by omega:0<d) (Prep).M (Prep).fineJordan (Prep).fineDisj _
  have hWd:Pairwise (Disjoint on fun i=>closure (W i)):=by
    intro i j hij
    exact (Prep).Cs.disj _ _ (fun he=>hij (oldFine_injective Q t he))
  obtain ⟨T⟩:=actual_physical_trim_frame (W:=W) (G:=(Qc.P t.val).E) hJ.isOpen hWU hWj
    (Qc.P t.val).compact (Qc.P t.val).connected (Qc.P t.val).full (Qc.P t.val).nontriv
    (actual_old_core_positive Q t) hWd
  let J:CrossingLevel MH U κ t.val A:={
    W:=W
    trim:=T
    O:=O
    outer:=hOuter
    openOuter:=hJ.isOpen
    B:=centerRadius (Pc:=Pc) (Qc:=Qc) MH t.val R
    B_pos:=actual_center_radius_pos (Pc:=Pc) (Qc:=Qc) MH t.val R
    B_sep:=actual_center_broad_disjoint (Pc:=Pc) (Qc:=Qc) MH t.val R
    disk_eq:=actual_center_disk_eq (Pc:=Pc) (Qc:=Qc) MH t.val R
    jordan:=hWj
    low:=fun i=>(actual_old_contour_buffer Q t i).2
    buffer:=by
      intro i z hz
      have hh:=R.inverseV i z ⟨(actual_old_contour_buffer Q t i).1 hz.1,hz.2⟩
      change MH.k (0+t.val) z ∈ (A.E ((MH.e t.val).symm i)) '' ball 0 (centerRadius (Pc:=Pc) (Qc:=Qc) MH t.val R ((MH.e t.val).symm i))
      have hE : A.E ((MH.e t.val).symm i) = R.E i := by
        dsimp [A,actualLevel,actualRegisteredLevel,centerDisk]
        rw [(MH.e t.val).apply_symm_apply]
      rw [Nat.zero_add,hE,centerRadius,(MH.e t.val).apply_symm_apply]
      exact hh }
  exact ⟨J,rfl,rfl⟩
end GeneralMultibrot.ActualPrimitivePseudoPriorCrossingLevel
