/-
Every true relative satellite child phase, not just an arbitrary
initial touching phase, is a punctured connected continuum at the
common old divider. Exact phase index reduction uses surjectivity of
the actual child return on its own true little fill.
-/
module
public import GeneralMultibrot.ActualArbitraryChildPhaseNoncut
@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualLittlePhaseHomeomorph
open GeneralMultibrot.ActualArbitraryChildPhaseNoncut
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
noncomputable section
namespace GeneralMultibrot.ActualRelativeChildAllPhasesNoncut
set_option maxHeartbeats 1200000

theorem actual_little_phase_image_mod {d n:ℕ} (hd:2≤d) {c:ℂ}
    (L:LittleReturn d c n)
    (hU:L.U=connectedComponentIn (((criticalIter d c)^[n]) ⁻¹' L.V) 0)
    (hVc:IsPreconnected L.V) (hVb:Bornology.IsBounded L.V)
    (h0:(0:ℂ)∈littleFill L) (k:ℕ) :
    (criticalIter d c)^[k] '' littleFill L=(criticalIter d c)^[k%n] '' littleFill L := by
  let f:=criticalIter d c
  let F:=f^[n]
  let K:=littleFill L
  have hF:F '' K=K := actual_return_image_little_fill hd L hU hVc hVb h0
  have hFI:∀r:ℕ,F^[r] '' K=K := by
    intro r
    induction r with
    | zero=>simp
    | succ r ih=>
      rw [show F^[r+1]=F ∘ F^[r] from Function.iterate_succ' F r]
      rw [show (F ∘ F^[r]) '' K=F '' (F^[r] '' K) from (image_image F (F^[r]) K).symm,ih,hF]
  have hFn:f^[k]=(f^[k%n]) ∘ (F^[k/n]) := by
    funext z
    change f^[k] z=f^[k%n] ((f^[n])^[k/n] z)
    rw [←Function.iterate_mul,←Function.iterate_add_apply,Nat.mod_add_div]
  change f^[k] '' K=f^[k%n] '' K
  rw [hFn,show (f^[k%n] ∘ F^[k/n]) '' K=f^[k%n] '' (F^[k/n] '' K) from (image_image (f^[k%n]) (F^[k/n]) K).symm,hFI]

/-- Actual true child phases at every relative parent return carry
nonempty punctured connected material, from one physical invariant
child access and exact phase membership. -/
theorem actual_relative_child_all_phases_noncut {d p q i:ℕ} (hd:2≤d) (hp:0<p) (hq:0<q)
    {c b:ℂ} (hc:c∈multibrotSet d) (hFix:(criticalIter d c)^[p] b=b)
    (L:LittleReturn d c (p*q))
    (hU:L.U=connectedComponentIn (((criticalIter d c)^[p*q]) ⁻¹' L.V) 0)
    (hVc:IsPreconnected L.V) (hVb:Bornology.IsBounded L.V) (hVf:IsPreconnected L.Vᶜ)
    (hSkip : ∀ z ∈ L.U, ∀ k : ℕ, 0 < k → k < p*q → (criticalIter d c)^[k] z ≠ 0)
    (h0:(0:ℂ)∈littleFill L) (hb:b∈(criticalIter d c)^[i] '' littleFill L)
    {A:ℝ} (hA:A∈landingAngles d hd c b) (hAP:(phaseAngle A)^(d^(p*q))=phaseAngle A) :
    ∀j:ℕ,
      let C:=(criticalIter d c)^[p*j] '' ((criticalIter d c)^[i] '' littleFill L)
      b∈C ∧ IsCompact C ∧ IsPreconnected C ∧ (C\{b}).Nonempty ∧ IsPreconnected (C\{b}) := by
  intro j
  let f:=criticalIter d c
  let P:=f^[p]
  let K:=littleFill L
  let C:=f^[p*j] '' (f^[i] '' K)
  have hFixed:∀j:ℕ,P^[j] b=b := by
    intro j
    induction j with
    | zero=>rfl
    | succ j ih=>rw [Function.iterate_succ_apply',ih];exact hFix
  have hbC:b∈C := by
    refine ⟨b,hb,?_⟩
    rw [Function.iterate_mul]
    exact hFixed j
  let r:ℕ:=(p*j+i)%(p*q)
  have hr:r<p*q := Nat.mod_lt _ (Nat.mul_pos hp hq)
  have hC:C=f^[r] '' K := by
    have hEq:C=f^[p*j+i] '' K := by
      dsimp [C]
      rw [image_image]
      congr 1
      funext z
      exact (Function.iterate_add_apply f (p*j) i z).symm
    rw [hEq,actual_little_phase_image_mod hd L hU hVc hVb h0 (p*j+i)]
  have hGeo:=actual_arbitrary_little_phase_noncut hd (Nat.mul_pos hp hq) hr hc L hU hVc hVb hVf hSkip h0
    (show b∈f^[r] '' K from hC ▸ hbC) hA hAP
  dsimp only at hGeo
  rw [←hC] at hGeo
  exact ⟨hbC,hGeo⟩

end GeneralMultibrot.ActualRelativeChildAllPhasesNoncut
