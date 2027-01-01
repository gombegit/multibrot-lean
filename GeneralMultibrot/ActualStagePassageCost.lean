/- Uniform degree-only polynomial loss through the complete actual
center-to-center path transport. No parent period enters the constants. -/
module
public import GeneralMultibrot.ActualRootTwoSidePre
public import GeneralMultibrot.SatellitePrescribedAttractingModel
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.SatellitePrescribedAttractingModel
namespace GeneralMultibrot.ActualMotionQuasisymmetry
set_option maxHeartbeats 2200000
lemma add_one_poly_bound {X A ℓ L:ℝ}{e:ℕ}(hX:1≤X)(hA:0≤A)(hℓ:0≤ℓ)
    (hL:L≤A*X^e*(1+ℓ)):1+L≤(1+A)*X^e*(1+ℓ):=by
  have hx:1≤X^e:=one_le_pow₀ hX
  have hh:1≤X^e*(1+ℓ):=one_le_mul_of_one_le_of_one_le hx (by linarith)
  nlinarith only [hL,hh]
theorem actual_passage_cost_bound {d:ℕ}(hd:2≤d){CB CC CD CE:ℝ}(hB:1≤CB)(hC:1≤CC)(hD:1≤CD)(hE:1≤CE)
    (eB eD:ℕ):
    ∃ K:ℝ,1≤K∧∀ {k J:ℕ},2≤k→k≤J→∀ℓ:ℝ,0≤ℓ→
      let q:=negativeWidth d k
      let r:=chartRadius d q
      let L₁:=CB*(1/(1-r))^eB*(1+ℓ)
      let L₂:=CC/q^4*(1+L₁)
      let L₃:=CD*(J:ℝ)^eD*(1+L₂)
      CE*(1+L₃)≤K*(J:ℝ)^(4*eB+8+eD)*(1+ℓ):=by
  let A:ℝ:=10000*(d:ℝ)^3
  let B:ℝ:=2*(d:ℝ)*((d:ℝ)-1)*A^2
  let K₁:=CB*B^eB
  let K₂:=CC*A^4*(1+K₁)
  let K₃:=CD*(1+K₂)
  let K:=CE*(1+K₃)
  have hD2:2≤(d:ℝ):=by exact_mod_cast hd
  have hA:1≤A:=by
    dsimp [A]
    have hD3:1≤(d:ℝ)^3:=one_le_pow₀ (by linarith)
    linarith
  have hB1:1≤B:=by
    dsimp [B]
    have h1:1≤2*(d:ℝ)*((d:ℝ)-1):=by nlinarith [sq_nonneg ((d:ℝ)-2)]
    have h2:1≤A^2:=one_le_pow₀ hA
    exact one_le_mul_of_one_le_of_one_le h1 h2
  have hK1:1≤K₁:=one_le_mul_of_one_le_of_one_le hB (one_le_pow₀ hB1)
  have hK2:1≤K₂:=one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hA)) (by linarith)
  have hK3:1≤K₃:=one_le_mul_of_one_le_of_one_le hD (by linarith)
  refine ⟨K,one_le_mul_of_one_le_of_one_le hE (by linarith),?_⟩
  intro k J hk hkJ ℓ hℓ q r L₁ L₂ L₃
  obtain ⟨hq,hq3,hqs⟩:=negativeWidth_props hd hk
  have hq1:q<1:=by linarith
  have hr:=chartRadius_nonzero hd (by rwa [abs_of_pos hq]) hq.ne'
  have hD0:0<(d:ℝ):=by linarith
  have hkR:2≤(k:ℝ):=by exact_mod_cast hk
  have hkJr:(k:ℝ)≤J:=by exact_mod_cast hkJ
  have hJ:1≤(J:ℝ):=by linarith
  have hR0:0<1-r:=by linarith [hr.1.2]
  have hqEq:q=1/(A*(k:ℝ)^2):=rfl
  have hqInv:1/q=A*(k:ℝ)^2:=by rw [hqEq,one_div_one_div]
  have hInv:1/(1-r)≤B*(J:ℝ)^4:=by
    have heq:1/(q^2/(2*(d:ℝ)*((d:ℝ)-1)))=2*(d:ℝ)*((d:ℝ)-1)*(1/q)^2:=by
      field_simp [hq.ne',show (d:ℝ)≠0 by linarith,show (d:ℝ)-1≠0 by linarith]
    calc _≤1/(q^2/(2*(d:ℝ)*((d:ℝ)-1))):=one_div_le_one_div_of_le (div_pos (sq_pos_of_pos hq) (by nlinarith [mul_pos hD0 (show 0<(d:ℝ)-1 by linarith)])) hr.2.2.1
      _=B*(k:ℝ)^4:=by rw [heq,hqInv];dsimp [B];ring
      _≤B*(J:ℝ)^4:=by gcongr
  have hL1:L₁≤K₁*(J:ℝ)^(4*eB)*(1+ℓ):=by
    dsimp [L₁,K₁]
    calc _≤CB*(B*(J:ℝ)^4)^eB*(1+ℓ):=by gcongr
       _=CB*B^eB*(J:ℝ)^(4*eB)*(1+ℓ):=by rw [mul_pow,pow_mul];ring
  have hCoeff:CC/q^4≤CC*A^4*(J:ℝ)^8:=by
    calc _=CC*(1/q)^4:=by rw [div_pow,one_pow,mul_one_div]
      _=CC*A^4*(k:ℝ)^8:=by rw [hqInv,mul_pow,←pow_mul];ring
      _≤CC*A^4*(J:ℝ)^8:=by gcongr
  have hL1p:=add_one_poly_bound hJ (zero_le_one.trans hK1) hℓ hL1
  have hL2:L₂≤K₂*(J:ℝ)^(4*eB+8)*(1+ℓ):=by
    have hL1n:0≤L₁:=mul_nonneg (mul_nonneg (by linarith) (pow_nonneg (div_nonneg zero_le_one hR0.le) _)) (by linarith)
    dsimp [L₂,K₂]
    calc
      _≤(CC*A^4*(J:ℝ)^8)*((1+K₁)*(J:ℝ)^(4*eB)*(1+ℓ)):=by
        exact mul_le_mul hCoeff hL1p (by linarith) (by exact mul_nonneg (mul_nonneg (by linarith) (pow_nonneg (by linarith) _)) (pow_nonneg (by linarith) _))
      _=CC*A^4*(1+K₁)*(J:ℝ)^(4*eB+8)*(1+ℓ):=by rw [pow_add];ring
  have hL2p:=add_one_poly_bound hJ (zero_le_one.trans hK2) hℓ hL2
  have hL3:L₃≤K₃*(J:ℝ)^(4*eB+8+eD)*(1+ℓ):=by
    dsimp [L₃,K₃]
    calc _≤CD*(J:ℝ)^eD*((1+K₂)*(J:ℝ)^(4*eB+8)*(1+ℓ)):=mul_le_mul_of_nonneg_left hL2p (by positivity)
      _=CD*(1+K₂)*(J:ℝ)^(4*eB+8+eD)*(1+ℓ):=by rw [pow_add];ring
  have hLast:=add_one_poly_bound hJ (zero_le_one.trans hK3) hℓ hL3
  exact (mul_le_mul_of_nonneg_left hLast (zero_le_one.trans hE)).trans_eq (by dsimp [K];ring)
end GeneralMultibrot.ActualMotionQuasisymmetry
