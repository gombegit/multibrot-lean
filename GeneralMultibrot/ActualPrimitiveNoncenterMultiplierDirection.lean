/- Exact normalized Banach-slice perturbation for a noncenter
periodic orbit: preserve each physical orbit point, change its
multiplier transversally. No parabolic simple-zero assertion.
SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveBanachEvaluation
import Mathlib.Analysis.Calculus.Deriv.Pow
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex Asymptotics
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveBanachEvaluation
namespace GeneralMultibrot.ActualPrimitiveNoncenterMultiplierDirection
set_option autoImplicit false
set_option maxHeartbeats 4500000

/-- A full degree-d jet-preserving polynomial is zero at all
orbit points, has nonzero derivative at z₀, and derivative zero
at every other orbit point. -/
theorem actual_multiplier_direction_polynomial {d p:ℕ}(hp:0<p)
    (z:ℕ→ℂ)(hz0:z 0≠0)
    (hzDistinct:∀ (i : ℕ), Nat.lt 0 i → i < p → z i ≠ z 0):
    ∃F:ℂ→ℂ,Differentiable ℂ F∧
      (fun w=>F w-F 0)=O[𝓝 0](fun w:ℂ=>w^(d+1))∧
      (∀i<p,F (z i)=0)∧deriv F (z 0)≠0∧
      (∀ (i : ℕ), Nat.lt 0 i → i < p → deriv F (z i) = 0):=by
  let q(w:ℂ):ℂ:=(w-z 0)*∏i∈Finset.Ico 1 p,(w-z i)^2
  let F(w:ℂ):ℂ:=w^(d+1)*q w
  have hq:Differentiable ℂ q:=by dsimp[q];fun_prop
  have hF:Differentiable ℂ F:=by dsimp[F];fun_prop
  have hJet:(fun w=>F w-F 0)=O[𝓝 0](fun w:ℂ=>w^(d+1)):=by
    have he:(fun w:ℂ=>w^(d+1)*q w)=O[𝓝 0](fun w:ℂ=>w^(d+1)):=by
      simpa using (Asymptotics.isBigO_refl (fun w:ℂ=>w^(d+1)) (𝓝 0)).mul
        ((hq.continuous.tendsto 0).isBigO_one ℂ)
    exact he.congr_left (fun w=>by simp[F,zero_pow (Nat.succ_ne_zero _)])
  have hAt0:F (z 0)=0:=by simp[F,q]
  have hAt:∀i<p,F (z i)=0:=by
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl|hi0
    · exact hAt0
    · have hprod:(∏j∈Finset.Ico 1 p,(z i-z j)^2)=0:=
        Finset.prod_eq_zero (Finset.mem_Ico.2 ⟨hi0,hi⟩) (by simp)
      simp[F,q,hprod]
  let G(w:ℂ):ℂ:=w^(d+1)*∏i∈Finset.Ico 1 p,(w-z i)^2
  have hG:Differentiable ℂ G:=by dsimp[G];fun_prop
  have hG0:G (z 0)≠0:=by
    apply mul_ne_zero (pow_ne_zero _ hz0)
    exact Finset.prod_ne_zero_iff.2 (fun i hi=>pow_ne_zero _ (sub_ne_zero.2 (hzDistinct i
      (Nat.succ_le_iff.mp (Finset.mem_Ico.1 hi).1) (Finset.mem_Ico.1 hi).2).symm))
  have hD0:deriv F (z 0)=G (z 0):=by
    have he:F=fun w=>G w*(w-z 0):=by funext w;dsimp[F,q,G];ring
    have hs : DifferentiableAt ℂ (fun w : ℂ => w-z 0) (z 0) := by fun_prop
    rw[he,deriv_fun_mul (hG (z 0)) hs]
    simp
  refine ⟨F,hF,hJet,hAt,by rwa[hD0],?_⟩
  intro i hi0 hi
  let A(w:ℂ):ℂ:=w^(d+1)*(w-z 0)*∏j∈(Finset.Ico 1 p).erase i,(w-z j)^2
  have hA:Differentiable ℂ A:=by dsimp[A];fun_prop
  have he:F=fun w=>A w*(w-z i)^2:=by
    funext w
    dsimp[F,q,A]
    rw[←Finset.prod_erase_mul _ _ (Finset.mem_Ico.2 ⟨hi0,hi⟩)]
    ring
  have hs : DifferentiableAt ℂ (fun w : ℂ => (w-z i)^2) (z i) := by fun_prop
  rw[he,deriv_fun_mul (hA (z i)) hs]
  have hh:deriv (fun w:ℂ=>(w-z i)^2) (z i)=0:=by
    simpa using (((hasDerivAt_id (z i)).sub_const (z i)).pow 2).deriv
  simp[hh]

/-- Exact affine multiplier variation in the actual normalized
Tan slice; all physical points of the cycle remain fixed for
every perturbation along this direction. -/
theorem actual_noncenter_multiplier_direction {d p:ℕ}{U:Set ℂ}
    (hU:IsOpen U)(hb:Bornology.IsBounded U)(hp:0<p)
    (k:Tan d U)(z:ℕ→ℂ)
    (hZU:∀i<p,z i∈U)(hz0:z 0≠0)
    (hzDistinct:∀ (i : ℕ), Nat.lt 0 i → i < p → z i ≠ z 0)
    (hDer:∀i<p,deriv (fn k) (z i)≠0):
    ∃v:Tan d U,∃c:ℂ,c≠0∧
      (∀t:ℂ,∀i<p,fn (k+t•v) (z i)=fn k (z i))∧
      (∀t:ℂ,(∏i∈Finset.range p,deriv (fn (k+t•v)) (z i))=
        (∏i∈Finset.range p,deriv (fn k) (z i))+t*c):=by
  obtain ⟨F,hF,hJet,hAt,hD0,hD⟩:=actual_multiplier_direction_polynomial (d:=d) hp z hz0 hzDistinct
  obtain ⟨v,hv⟩:=exists_tan hb hF.diffContOnCl hJet
  have hLine:∀t:ℂ,∀w∈U,fn (k+t•v) w=fn k w+t*F w:=by
    intro t w hw
    rw[fn_line k v t (subset_closure hw),fn_of v (subset_closure hw),hv,add_sub_cancel_right]
  have hDerLine:∀t:ℂ,∀w∈U,deriv (fn (k+t•v)) w=deriv (fn k) w+t*deriv F w:=by
    intro t w hw
    have he:fn (k+t•v)=ᶠ[𝓝 w](fun x=>fn k x+t*F x):=
      Filter.eventually_of_mem (hU.mem_nhds hw) (fun x hx=>hLine t x hx)
    rw[he.deriv_eq,deriv_fun_add ((fn_diff k).1.differentiableAt (hU.mem_nhds hw))
      ((hF w).const_mul t),deriv_const_mul t (hF w)]
  let P:ℂ:=∏i∈Finset.Ico 1 p,deriv (fn k) (z i)
  let c:ℂ:=deriv F (z 0)*P
  have hP:P≠0:=Finset.prod_ne_zero_iff.2 fun i hi=>hDer i (Finset.mem_Ico.1 hi).2
  have hc:c≠0:=mul_ne_zero hD0 hP
  have hRange:Finset.range p=insert 0 (Finset.Ico 1 p):=by
    ext i;simp only[Finset.mem_range,Finset.mem_insert,Finset.mem_Ico];omega
  have h0N:0∉Finset.Ico 1 p:=by simp
  refine ⟨v,c,hc,?_,?_⟩
  · intro t i hi;rw[hLine t (z i) (hZU i hi),hAt i hi,mul_zero,add_zero]
  · intro t
    have he:∏i∈Finset.Ico 1 p,deriv (fn (k+t•v)) (z i)=P:=by
      apply Finset.prod_congr rfl
      intro i hi
      obtain ⟨hi1,hip⟩:=Finset.mem_Ico.1 hi
      rw[hDerLine t (z i) (hZU i hip),hD i (Nat.succ_le_iff.mp hi1) hip,mul_zero,add_zero]
    rw[hRange,Finset.prod_insert h0N,Finset.prod_insert h0N,he,
      hDerLine t (z 0) (hZU 0 hp)]
    dsimp[c,P];ring

end GeneralMultibrot.ActualPrimitiveNoncenterMultiplierDirection
