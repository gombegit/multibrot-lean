/- Actual small generator loops around arbitrary compact full holes,
not necessarily locally connected, and free-homotopy functoriality. -/
module
public import GeneralMultibrot.ActualPrimitivePeripheralLoopLift
public import GeneralMultibrot.CanonicalOrdinaryInnerCollar
public import GeneralMultibrot.CanonicalWinding
@[expose] public section
noncomputable section
open Set Topology Filter Function Complex Metric
open GeneralMultibrot.ActualPrimitivePeripheralLoopLift
open GeneralMultibrot.CanonicalWinding GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.AnnularCollarCover (annularExp)
open GeneralMultibrot.AnnularMarking (WindingWitness winding_witness_closes)
open GeneralMultibrot.ExteriorWinding
namespace GeneralMultibrot.ActualPrimitiveSmallPeripheralLoop
set_option maxHeartbeats 3000000
local notation "I₀"=>unitInterval

def extI (a:C(I₀,ℂ))(t:ℝ):ℂ:=a (projIcc 0 1 zero_le_one t)
theorem extI_at (a:C(I₀,ℂ))(t:I₀):extI a t=a t:=by simp [extI,projIcc_of_mem,t.property]

/-- The ordinary free homotopy on the true square is exactly a
winding homotopy after the usual real-coordinate extension. -/
theorem actual_wind_of_loopHom {Y:Set ℂ}{a b:C(I₀,ℂ)}(H:LoopHom Y a b)
    {x:ℂ}(hx:x∉Y):wind (extI a) x=wind (extI b) x:=by
  obtain ⟨Q,hQ,h0,h1,hEnd⟩:=H
  let J:ℂ→ℂ:=fun z=>Q (projIcc 0 1 zero_le_one z.re,projIcc 0 1 zero_le_one z.im)
  have hJ:Continuous J:=Q.continuous.comp
    ((continuous_projIcc.comp continuous_re).prodMk (continuous_projIcc.comp continuous_im))
  apply FreeHtpy.wind_eq (Y:=Y) ?_ hx
  refine ⟨J,hJ.continuousOn,fun z _=>hQ _,?_,?_,?_⟩
  · intro t ht
    change Q (projIcc 0 1 zero_le_one ((t:ℂ)*I).re,projIcc 0 1 zero_le_one ((t:ℂ)*I).im)=extI a t
    simp only [mul_re,mul_im,ofReal_re,ofReal_im,I_re,I_im,mul_zero,mul_one,zero_mul,
      sub_zero,add_zero,projIcc_of_mem zero_le_one ht,extI]
    rw [show projIcc (0:ℝ) 1 zero_le_one 0=0 from projIcc_of_mem _ z0]
    exact h0 _
  · intro t ht
    change Q (projIcc 0 1 zero_le_one (1+(t:ℂ)*I).re,projIcc 0 1 zero_le_one (1+(t:ℂ)*I).im)=extI b t
    simp only [add_re,add_im,one_re,one_im,mul_re,mul_im,ofReal_re,ofReal_im,I_re,I_im,
      mul_zero,mul_one,zero_mul,sub_zero,add_zero,zero_add,extI]
    rw [show projIcc (0:ℝ) 1 zero_le_one 1=1 from projIcc_of_mem _ z1]
    exact h1 _
  · intro t ht
    change Q (projIcc 0 1 zero_le_one ((t:ℂ)+I).re,projIcc 0 1 zero_le_one ((t:ℂ)+I).im)=
      Q (projIcc 0 1 zero_le_one ((t:ℂ)).re,projIcc 0 1 zero_le_one ((t:ℂ)).im)
    simp only [add_re,add_im,ofReal_re,ofReal_im,I_re,I_im,zero_add,add_zero]
    rw [show projIcc (0:ℝ) 1 zero_le_one 1=1 from projIcc_of_mem _ z1,
      show projIcc (0:ℝ) 1 zero_le_one 0=0 from projIcc_of_mem _ z0]
    exact hEnd _

/-- A nonzero physical winding witness forbids contraction in any
actual domain omitting its marked point. -/
theorem actual_winding_not_contractible {Y:Set ℂ}{a:C(I₀,ℂ)}{x:ℂ}
    (hx:x∉Y){L:ℝ→ℂ}(W:WindingWitness (extI a) x 1 L):¬ConstLoop Y a:=by
  rintro ⟨b,H⟩
  have hH:=H
  obtain ⟨Q,hQ,_,h1,_⟩:=hH
  have hb:b∈Y:=by
    have he:=hQ (1,0)
    rw [h1 0] at he
    exact he
  have hxB:b≠x:=fun he=>hx (he ▸ hb)
  have hW:=actual_wind_of_loopHom H hx
  have hwA:=wind_eq W.cont W.log_eq
  have hwB:=wind_eq (J:=extI (ContinuousMap.const I₀ b)) (q:=x)
    (L:=fun _=>log (b-x)) continuousOn_const
    (by intro t ht;change exp (log (b-x))=b-x;exact exp_log (sub_ne_zero.mpr hxB))
  rw [W.delta] at hwA
  simp only [Nat.cast_one,one_mul,add_sub_cancel_left] at hwA
  rw [show log (b-x)-log (b-x)=0 from sub_self _] at hwB
  rw [hW,←hwB] at hwA
  exact two_pi_I_ne_zero hwA

/-- Mapping an actual free homotopy through a continuous map on the
true region. The new endpoint paths are literal compositions. -/
theorem actual_loopHom_map {Y Z:Set ℂ}{a b a' b':C(I₀,ℂ)}
    (H:LoopHom Y a b){f:ℂ→ℂ}(hf:ContinuousOn f Y)(hm:MapsTo f Y Z)
    (ha:∀t,a' t=f (a t))(hb:∀t,b' t=f (b t)):LoopHom Z a' b':=by
  obtain ⟨Q,hQ,h0,h1,hEnd⟩:=H
  let R:C(I₀×I₀,ℂ):=⟨f ∘ Q,hf.comp_continuous Q.continuous hQ⟩
  refine ⟨R,fun z=>hm (hQ z),?_,?_,?_⟩
  · intro t;change f (Q (0,t))=a' t;rw [h0,ha]
  · intro t;change f (Q (1,t))=b' t;rw [h1,hb]
  · intro s;change f (Q (s,1))=f (Q (s,0));rw [hEnd]

/-- Every point sufficiently close to K in its exterior is the base
of an actual arbitrarily small peripheral loop with winding +1
about every point of K. No boundary regularity assumed. -/
theorem actual_small_peripheral_loop {K O:Set ℂ}(hK:IsCompact K)
    (hConn:IsPreconnected K)(hFull:IsPreconnected Kᶜ)(hNon:K.Nontrivial)
    (hO:IsOpen O)(hKO:K⊆O):
    ∃V:Set ℂ,IsOpen V∧K⊆V∧∀x∈V\K,∃a:C(I₀,ℂ),
      a 0=x∧a 1=x∧(∀t,a t∈O\K)∧
      ∀q∈K,∃L:ℝ→ℂ,WindingWitness (extI a) q 1 L:=by
  obtain ⟨φ,θ,E⟩:=exterior_pair_exists hK hConn hFull hNon
  obtain ⟨ρ,hρ,hLow⟩:=E.low hO hKO
  let V:Set ℂ:=interior {x:ℂ|x∉K→‖θ x‖<Real.exp ρ}
  have hV:K⊆V:=fun x hx=>mem_interior_iff_mem_nhds.mpr
    (E.near hx (Real.one_lt_exp_iff.mpr hρ))
  refine ⟨V,isOpen_interior,hV,?_⟩
  intro x hx
  have hn:1<‖θ x‖:=E.theta_maps hx.2
  have hn0:θ x≠0:=norm_pos_iff.mp (one_pos.trans hn)
  have hB:‖θ x‖<Real.exp ρ:=interior_subset hx.1 hx.2
  let s:ℂ:=log (θ x)/(2*(Real.pi:ℂ))
  have hScale:2*(Real.pi:ℂ)≠0:=by exact mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)
  have hExp:annularExp s=θ x:=by
    unfold annularExp s
    rw [←mul_div_assoc,mul_div_cancel_left₀ _ hScale,exp_log hn0]
  have hMod(t:ℝ):‖annularExp (s+(t:ℂ)*I)‖=‖θ x‖:=by
    have h0:=annularExp_loop_norm s 0
    simp only [ofReal_zero,zero_mul,add_zero] at h0
    rw [annularExp_loop_norm,←h0,hExp]
  have hs:0<s.re:=by
    unfold s
    rw [show 2*(Real.pi:ℂ)=((2*Real.pi:ℝ):ℂ) by push_cast;ring,div_ofReal_re,log_re]
    exact div_pos (Real.log_pos hn) (by positivity)
  have hExt(t:ℝ):annularExp (s+(t:ℂ)*I)∈exterior:=by
    change 1<‖annularExp (s+(t:ℂ)*I)‖
    rw [hMod];exact hn
  let a:C(I₀,ℂ):=⟨fun t=>φ (annularExp (s+((t:ℝ):ℂ)*I)),
    E.phi_diff.continuousOn.comp_continuous (by unfold annularExp;fun_prop) (fun t=>hExt t)⟩
  have ha0:a 0=x:=by
    change φ (annularExp (s+((0:ℝ):ℂ)*I))=x
    simp only [ofReal_zero,zero_mul,add_zero,hExp,E.right x hx.2]
  refine ⟨a,ha0,?_,fun t=>⟨hLow _ (hExt t) (by rw [hMod];exact hB),E.phi_maps (hExt t)⟩,?_⟩
  · change φ (annularExp (s+((1:ℝ):ℂ)*I))=x
    unfold annularExp
    rw [ofReal_one,one_mul,mul_add,Complex.exp_add,Complex.exp_two_pi_mul_I,mul_one,←show annularExp s=exp (2*(Real.pi:ℂ)*s) from rfl,hExp,E.right x hx.2]
  · intro q hq
    obtain ⟨lam,hlam,hLim⟩:=E.phi_norm
    obtain ⟨L,W⟩:=exterior_winding_from_normalization E.phi_diff
      (fun w hw he=>E.phi_maps hw (he.symm ▸ hq)) hlam hLim hs
    refine ⟨L,W.cont,?_,W.delta⟩
    intro t ht
    rw [W.log_eq t ht]
    congr 1
    change φ (annularExp (s+(t:ℂ)*I))=a (projIcc 0 1 zero_le_one t)
    simp [a,projIcc_of_mem zero_le_one ht]
end GeneralMultibrot.ActualPrimitiveSmallPeripheralLoop
#print axioms GeneralMultibrot.ActualPrimitiveSmallPeripheralLoop.actual_wind_of_loopHom
#print axioms GeneralMultibrot.ActualPrimitiveSmallPeripheralLoop.actual_winding_not_contractible
#print axioms GeneralMultibrot.ActualPrimitiveSmallPeripheralLoop.actual_small_peripheral_loop
