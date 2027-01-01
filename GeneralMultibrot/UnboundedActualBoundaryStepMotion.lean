/- True marked motion of every preimage of the characteristic
boundary under the actual degree-d polynomial iterate, with all
prescribed finite initial critical orbit marks. -/
module
public import GeneralMultibrot.UnboundedActualMotionBoundaryLabels
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.UnboundedActualMotionBoundaryLabels
open GeneralMultibrot.UnboundedActualCapMotionLift
open GeneralMultibrot.PolynomialCovering GeneralMultibrot.Slod
namespace GeneralMultibrot.UnboundedActualBoundaryStepMotion
set_option maxHeartbeats 2200000

structure Carry {ι ιW:Type*}(d t:ℕ)(c:ℂ → ℂ)(Γ Γ':ι → ℂ → ℂ)
    (w:ιW → ℂ → ℂ)(μ μ':ℂ)(h:ℂ≃ₜℂ):Prop where
  lift:∀a x,(criticalIter d (c μ))^[t] x=Γ a μ  → 
    (criticalIter d (c μ'))^[t] (h x)=Γ' a μ'
  marks:∀i,h (w i μ)=w i μ'

lemma Carry.trans {ι ιW:Type*}{d t:ℕ}{c:ℂ → ℂ}{Γ Γ' Γ'':ι → ℂ → ℂ}
    {w:ιW → ℂ → ℂ}{μ μ' μ'':ℂ}{h h':ℂ≃ₜℂ}
    (H:Carry d t c Γ Γ' w μ μ' h)(H':Carry d t c Γ' Γ'' w μ' μ'' h'):
    Carry d t c Γ Γ'' w μ μ'' (h.trans h') :=
  ⟨fun a x hx=>H'.lift a _ (H.lift a x hx),fun i=>by rw [Homeomorph.trans_apply,H.marks,H'.marks]⟩

/-- Actual one-step motion. Critical values of the iterate and
images of every marked point are excluded by the genuine moving
boundary, so the entire preimage is transported without branch changes.
Finite prefix noncollision is an explicit input, available from the
actual near-root prefix theorem on nonzero multiplier disks. -/
theorem actual_step_boundary_motion {ι ιW:Type*}{d n l m:ℕ}(hd:0<d)
    {S:Set ℂ}{c:ℂ → ℂ}{Γ:ι → ℂ → ℂ}{w:ιW → ℂ → ℂ}
    (B:Boundary d ((l+1)*n) S c Γ w)
    (hm:m≤n)(hc:DifferentiableOn ℂ c S)
    (hwD:∀ i,DifferentiableOn ℂ (w i) S)
    (hwP:∀ μ∈S,∀i,(criticalIter d (c μ))^[n] (w i μ)=w i μ)
    (hwI:∀μ∈S,Injective (fun i=>w i μ))
    {φ:ℂ → ℂ}(hφ:DifferentiableOn ℂ φ (ball 0 1))
    (hφm:∀s∈ball (0:ℂ) 1,φ s∈S)
    (hZi:∀s∈ball (0:ℂ) 1,Injective (fun i:Fin m=>criticalOrbit d (c (φ s)) (i+1)))
    (hZW:∀s∈ball (0:ℂ) 1,∀(i:Fin m) j,criticalOrbit d (c (φ s)) (i+1)≠w j (φ s)):
    ∃ H:Motion,∀ s∈ball (0:ℂ) 1,
      Carry d (l*n) c Γ Γ w (φ 0) (φ s) (H.H s) ∧
      (∀ i : ℕ, 0 < i → i ≤ m → H.H s (criticalOrbit d (c (φ 0)) i)=criticalOrbit d (c (φ s)) i):=by
  let c':ℂ → ℂ:=c∘φ
  let Γ':ι → ℂ → ℂ:=fun a=>Γ a∘φ
  let v:Sum ιW (Fin m) → ℂ → ℂ:=fun i s=>match i with
    | .inl j=>w j (φ s)
    | .inr j=>criticalOrbit d (c (φ s)) (j+1)
  have hc':DifferentiableOn ℂ c' (ball 0 1):=hc.comp hφ hφm
  have hΓ:∀a,DifferentiableOn ℂ (Γ' a) (ball 0 1):=
    fun a=>(B.diff a).comp hφ hφm
  have hv:∀i,DifferentiableOn ℂ (v i) (ball 0 1):=by
    rintro (i|j)
    · exact (hwD i).comp hφ hφm
    · exact (differentiable_criticalOrbit d (j+1)).comp_differentiableOn hc'
  have hΓI:∀a b,∀s∈ball (0:ℂ) 1,Γ' a s=Γ' b s → EqOn (Γ' a) (Γ' b) (ball 0 1):=by
    intro a b s hs he
    rw [B.inj (φ s) (hφm s hs) he];intro _ _;rfl
  have hvI:∀i j,∀s∈ball (0:ℂ) 1,v i s=v j s → EqOn (v i) (v j) (ball 0 1):=by
    rintro (i|i) (j|j) s hs he
    · have he':i=j:=hwI (φ s) (hφm s hs) he
      rw [he'];intro _ _;rfl
    · exact False.elim (hZW s hs j i he.symm)
    · exact False.elim (hZW s hs i j he)
    · have he':i=j:=hZi s hs he
      rw [he'];intro _ _;rfl
  have hCrit:∀a,∀s∈ball (0:ℂ) 1,Γ' a s∉criticalValueSet d (c' s) (l*n):=by
    intro a s hs
    apply not_mem_criticalValueSet_iff.2
    intro i hi hIn
    exact B.ne_z a (φ s) (hφm s hs) i hi
      (hIn.trans (Nat.mul_le_mul_right n (Nat.le_succ l)))
  have hMark:∀a i,∀s∈ball (0:ℂ) 1,
      (criticalIter d (c' s))^[l*n] (v i s)≠Γ' a s:=by
    intro a i s hs
    rcases i with i|i
    · have hFix:∀r:ℕ,(criticalIter d (c' s))^[r*n] (w i (φ s))=w i (φ s):=by
        intro r
        induction r with
        |zero=>simp
        |succ r ih=>
          have hP':(criticalIter d (c' s))^[n] (w i (φ s))=w i (φ s):=hwP (φ s) (hφm s hs) i
          rw [Nat.succ_mul,Function.iterate_add_apply,hP',ih]
      change (criticalIter d (c' s))^[l*n] (w i (φ s))≠Γ a (φ s)
      rw [hFix l]
      exact (B.ne_w a (φ s) (hφm s hs) i).symm
    · change (criticalIter d (c' s))^[l*n] (criticalOrbit d (c' s) (i+1))≠Γ a (φ s)
      rw [criticalOrbit,←Function.iterate_add_apply]
      have hle:(l*n+(i:ℕ)+1)≤(l+1)*n:=by rw [Nat.succ_mul];have :=i.2;omega
      have hne:=B.ne_z a (φ s) (hφm s hs) (l*n+(i:ℕ)+1) (by omega) hle
      exact (by simpa [criticalOrbit,Nat.add_assoc,c'] using Ne.symm hne)
  obtain ⟨H,hHL,hHV⟩:=actual_cap_marked_motion hd (l*n) hc' Γ' v hΓ hv hΓI hvI hCrit hMark
  refine ⟨H,fun s hs=>⟨⟨fun a x hx=>hHL a x hx s hs,fun i=>hHV (.inl i) s hs⟩,?_⟩⟩
  intro i hi hmi
  let k:Fin m:=⟨i-1,by omega⟩
  have hk:(k:ℕ)+1=i:=by dsimp[k];omega
  have hh:=hHV (.inr k) s hs
  change H.H s (criticalOrbit d (c (φ 0)) ((k:ℕ)+1))=criticalOrbit d (c (φ s)) ((k:ℕ)+1) at hh
  simpa [hk] using hh

end GeneralMultibrot.UnboundedActualBoundaryStepMotion
