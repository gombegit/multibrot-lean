/- Changing the lower real label by a literal integer is
equivalent to prepending that integer's actual high exterior
turn. In paired comparisons the same turn is transported
pointwise by the true normalized exterior, so the relative
comparison also holds for independently unwrapped forward
marks with the SAME integer correction on both sides. -/
module
public import GeneralMultibrot.ActualB13ConnectorAttachedArm
public import GeneralMultibrot.ActualB13HighArmPath
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualB13LandedPathClass
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 1700000
local notation "I₁"=>Icc (0:ℝ) 1
local notation "cat"=>ActualB13LandedPathClass.join

def highPhysicalTurn {d:ℕ}(hd:2≤d)(c:ℂ)(H A₀:ℝ)(k:ℤ)(t:ℝ):ℂ:=
  directPhysicalStrip hd c (H,A₀+(k:ℝ)*t)

theorem actual_high_physical_turn_arm {d:ℕ}(hd:2≤d){c y:ℂ}(hc:c∈multibrotSet d)
    {H A₀ A:ℝ}(hH:0<H)(hA:A∈landingAngles d hd c y)(k:ℤ):
    Lnd (positivePostcritical d c)ᶜ
      (cat (highPhysicalTurn hd c H A₀ k) (highPhysicalArm hd c y H A₀ A))
      (highPhysicalArm hd c y H A₀ (A+k)):=by
  let L:ℝ→ℂ:=fun t=>(H:ℂ)+(2*Real.pi*(A₀+(k:ℝ)*t):ℝ)*I
  let S:ℂ:=(H:ℂ)+(2*Real.pi*A₀:ℝ)*I
  let G:=highLogArm H A₀ A
  let b:ℂ:=(2*Real.pi*A:ℝ)*I
  have hb:b.re=0:=by simp[b,mul_re]
  have hL:Continuous L:=by dsimp[L];fun_prop
  have hLP:∀t∈I₁,0<(L t).re∧globalChi d hd c (exp (L t))=highPhysicalTurn hd c H A₀ k t:=by
    intro t ht
    refine ⟨by simpa[L,add_re,mul_re] using hH,?_⟩
    simp only[L,highPhysicalTurn,directPhysicalStrip,rayPt,phaseAngle,exp_add,←ofReal_exp]
  have hL0:L 0=S:=by simp[L,S]
  have hL1:L 1=S+(k:ℂ)*(2*(Real.pi:ℂ)*I):=by dsimp[L,S];push_cast;ring
  have hCone:∀ᶠ t in 𝓝[<] (1:ℝ),‖G t-b‖≤1*(G t).re:=by
    have HT:∀ᶠ t in 𝓝[<] (1:ℝ),t∈Ioo (1/2) 1:=Ioo_mem_nhdsLT (by norm_num)
    filter_upwards[HT] with t ht
    have he:G t=(2*H*(1-t):ℝ)+b:=actual_highLogArm_tail H A₀ A ht.1.le
    rw[he,add_sub_cancel_right,add_re,hb,add_zero,ofReal_re,norm_real,
      Real.norm_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) hH.le) (sub_nonneg.2 ht.2.le)),one_mul]
  exact actual_connector_attached_high_arm hd hc hH hA hL.continuousOn hLP hL0 hL1
    (actual_highLogArm_continuous H A₀ A).continuousOn
    (actual_highLogArm_zero H A₀ A) (actual_highLogArm_one H A₀ A)
    (fun t ht=>actual_highLogArm_pos hH ht.2) (fun _ _=>rfl) zero_le_one hCone

theorem actual_paired_high_arm_integer_shift {d M:ℕ}(hd:2≤d){a b x y:ℂ}
    (ha:a∈multibrotSet d)(hb:b∈multibrotSet d)
    {H A₀ A B R:ℝ}(hR:0<R)(hH:R≤H)
    (hA:A∈landingAngles d hd a x)(hB:B∈landingAngles d hd b y)
    (F:ℂ≃ₜℂ)(hF:MapsTo F (finitePostcritical d a M)ᶜ (finitePostcritical d b M)ᶜ)
    (hOuter:∀t≥R,∀θ:ℝ,F (directPhysicalStrip hd a (t,θ))=directPhysicalStrip hd b (t,θ))
    (hClass:Lnd (finitePostcritical d b M)ᶜ
      (F∘highPhysicalArm hd a x H A₀ A) (highPhysicalArm hd b y H A₀ B))
    (k:ℤ):
    Lnd (finitePostcritical d b M)ᶜ
      (F∘highPhysicalArm hd a x H A₀ (A+k)) (highPhysicalArm hd b y H A₀ (B+k)):=by
  have hT:=actual_high_physical_turn_arm hd ha (A₀:=A₀) (hR.trans_le hH) hA k
  have hT':=actual_high_physical_turn_arm hd hb (A₀:=A₀) (hR.trans_le hH) hB k
  have haM:=finitePostcritical_subset_positive d a M
  have hbM:=finitePostcritical_subset_positive d b M
  have h1:=(hT.mono (compl_subset_compl.2 haM)).comp F.continuous hF
  have h2:=hT'.mono (compl_subset_compl.2 hbM)
  let r:=highPhysicalTurn hd b H A₀ k
  have hRpath:FullPath (finitePostcritical d b M)ᶜ
      (directPhysicalStrip hd b (H,A₀)) (directPhysicalStrip hd b (H,A₀)) r:=by
    have hC:ContinuousOn r I₁:=(continuousOn_directPhysicalStrip hd hb).comp
      (show Continuous (fun t:ℝ=>(H,A₀+(k:ℝ)*t)) by fun_prop).continuousOn
      (fun _ _=>hR.trans_le hH)
    refine ⟨hC,?_,?_,?_⟩
    · intro t ht e
      have HH:=directPhysicalStrip_green hd hb (q:=(H,A₀+(k:ℝ)*t)) (hR.trans_le hH)
      have HR:=greenPotential_zero_of_mem_filled hd (actual_positive_postcritical_in_filled hd hb (hbM e))
      change greenPotential d b (r t)=H at HH
      rw[HH] at HR
      exact (hR.trans_le hH).ne' HR
    · simp[r,highPhysicalTurn]
    · simp[ r,highPhysicalTurn,directPhysicalStrip,phaseAngle_add_int]
  have hStart:r 1=(F∘highPhysicalArm hd a x H A₀ A) 0:=by
    rw[hRpath.2.2.2]
    have hStartArm:=(actual_high_physical_arm_path hd ha (A₀:=A₀) (hR.trans_le hH) hA).2.2.1
    change directPhysicalStrip hd b (H,A₀)=F (highPhysicalArm hd a x H A₀ A 0)
    rw[hStartArm,hOuter H hH A₀]
  have h3:=hRpath.refl_class.cat hClass hStart
  have hEq:EqOn (F∘cat (highPhysicalTurn hd a H A₀ k) (highPhysicalArm hd a x H A₀ A))
      (cat r (F∘highPhysicalArm hd a x H A₀ A)) I₁:=by
    intro t ht
    by_cases e:t≤1/2
    · simp only[Function.comp_def,ActualB13LandedPathClass.join,if_pos e,r,highPhysicalTurn]
      exact hOuter H hH _
    · simp only[Function.comp_def,ActualB13LandedPathClass.join,if_neg e]
  have h1':=h1.congr hEq (fun _ _=>rfl)
  exact h1'.symm.trans (h3.trans h2)

end GeneralMultibrot.ActualNormalizedFilledEnd
