/- Actual all-depth coherent degree-d corrected inverse complement
markings. The only hypothesis of this construction is the actual
base pair with its lifted square and adjacent physical homotopy.
It does not assume any correspondence of compact component labels.
Reconstructed proof, fresh kernel validation pending. -/
module
public import GeneralMultibrot.ActualPrimitiveCoherentRootStep
@[expose] public section
noncomputable section
open Set Filter Topology Complex
open Function hiding extend
open GeneralMultibrot
open GeneralMultibrot.ActualPrimitiveMarkedRootStage GeneralMultibrot.ActualPrimitiveCoherentRootStep
namespace GeneralMultibrot.ActualPrimitiveCoherentMarkTower
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2800000

def pre (F:ℂ→ℂ)(X:Set ℂ):ℕ→Set ℂ
  | 0 => X
  | n + 1 => F⁻¹'(pre F X n)

theorem actual_pre_eq(F:ℂ→ℂ)(X:Set ℂ)(n:ℕ):
    pre F X n=(F^[n])⁻¹'X:=by
  induction n with
  |zero=>simp[pre]
  |succ n ih=>rw[pre,ih,iterate_succ];rfl

theorem actual_pre_sub {F:ℂ→ℂ}{X:Set ℂ}(h:F⁻¹'X⊆X)(n:ℕ):pre F X (n+1)⊆pre F X n:=by
  induction n with
  |zero=>exact h
  |succ n ih=>exact preimage_mono ih

theorem actual_pre_open {F:ℂ→ℂ}{X:Set ℂ}(hF:Continuous F)(hX:IsOpen X)(n:ℕ):IsOpen (pre F X n):=by
  rw[actual_pre_eq]
  exact hX.preimage (hF.iterate _)

theorem actual_pre_avoids {F:ℂ→ℂ}{X:Set ℂ}(h:F⁻¹'X⊆X){a:ℂ}(ha:a∉X)(n:ℕ):
    a∉pre F X n:=by
  induction n with
  |zero=>exact ha
  |succ n ih=>exact fun he=>ih (actual_pre_sub h n he)

structure Adjacent (d:ℕ)(P G:ℂ→ℂ)(X Y:Set ℂ)(n:ℕ) where
  H:↥(pre P X n)≃ₜ↥(pre G Y n)
  J:↥(pre P X (n+1))≃ₜ↥(pre G Y (n+1))
  sq:∀z∈pre P X (n+1),G (extend J z)=extend H (P z)
  deck:DeckMap d (pre P X (n+1)) (extend J)
  htp:Htp (pre P X (n+1)) (pre G Y n) (extend H) (extend J)

structure Tower (d:ℕ)(P G:ℂ→ℂ)(X Y:Set ℂ) where
  H:∀n:ℕ,↥(pre P X n)≃ₜ↥(pre G Y n)
  sq:∀n z,z∈pre P X (n+1)→G (extend (H (n+1)) z)=extend (H n) (P z)
  deck:∀n,DeckMap d (pre P X (n+1)) (extend (H (n+1)))
  htp:∀n,Htp (pre P X (n+1)) (pre G Y n) (extend (H n)) (extend (H (n+1)))

variable {d:ℕ}(hd:0<d){a c:ℂ}(φ:ℂ≃ₜℂ)
variable (hEquiv:∀z ζ:ℂ,ζ^d=1→φ (ζ*z)=ζ*φ z)
variable {X Y:Set ℂ}(hX:IsOpen X)(hY:IsOpen Y)(ha:a∉X)(hc:c∉Y)
local notation "P" => criticalIter d a
local notation "G" => (criticalIter d c∘φ)
variable (hPN:(criticalIter d a)⁻¹'X⊆X)(hGN:(criticalIter d c∘φ)⁻¹'Y⊆Y)

include hd hEquiv hX hY ha hc hPN hGN in
theorem actual_next_adjacent (n:ℕ)(A:Adjacent d P G X Y n):
    ∃J:↥(pre P X (n+2))≃ₜ↥(pre G Y (n+2)),
      (∀z∈pre P X (n+2),G (extend J z)=extend A.J (P z))∧
      DeckMap d (pre P X (n+2)) (extend J)∧
      Htp (pre P X (n+2)) (pre G Y (n+1)) (extend A.J) (extend J):=by
  have hP:Continuous P:=by unfold criticalIter;fun_prop
  have hQ:Continuous (criticalIter d c):=by unfold criticalIter;fun_prop
  have hG:Continuous G:=hQ.comp φ.continuous
  exact actual_coherent_root_step hd φ hEquiv (actual_pre_open hP hX n) (actual_pre_open hG hY n)
    (actual_pre_avoids hPN ha n) (actual_pre_avoids hGN hc n)
    (actual_pre_sub hPN n) (actual_pre_sub hGN n) A.H A.J A.sq A.deck A.htp

def advance (n:ℕ)(A:Adjacent d P G X Y n):Adjacent d P G X Y (n+1):=
  let w:=actual_next_adjacent hd φ hEquiv hX hY ha hc hPN hGN n A
  ⟨A.J,w.choose,w.choose_spec.1,w.choose_spec.2.1,w.choose_spec.2.2⟩

def sequence (A:Adjacent d P G X Y 0):∀n:ℕ,Adjacent d P G X Y n
  | 0 => A
  | n + 1 => advance hd φ hEquiv hX hY ha hc hPN hGN n
      (sequence A n)

include hd hEquiv hX hY ha hc hPN hGN in
theorem actual_coherent_mark_tower (A:Adjacent d P G X Y 0):
    ∃T:Tower d P G X Y,T.H 0=A.H:=by
  let B:=sequence hd φ hEquiv hX hY ha hc hPN hGN A
  have hStep(n:ℕ):(B (n+1)).H=(B n).J:=rfl
  refine ⟨⟨fun n=>(B n).H,?_,?_,?_⟩,rfl⟩
  · intro n z hz;rw[hStep];exact (B n).sq z hz
  · intro n;rw[hStep];exact (B n).deck
  · intro n;rw[hStep];exact (B n).htp

end GeneralMultibrot.ActualPrimitiveCoherentMarkTower
