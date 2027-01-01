/- Physical fixed-end radial push through one genuine global
bush chart. Every point of the homotopy stays in the true
mark complement by the actual annular exclusion. Adapted
from Kaarel Kurik, MLC/RzF.lean, commit 1927e00ddc59,
using the recovered literal Lnd class. -/
module
public import GeneralMultibrot.ActualB13PhysicalLoopClassGlue
@[expose] public section
noncomputable section
open Set Filter Topology Function Metric Complex
namespace GeneralMultibrot.ActualB13LandedPathClass
set_option maxHeartbeats 2200000
local notation "I₁"=>Icc (0:ℝ) 1
local notation "I₀"=>Ico (0:ℝ) 1

def chartPush (χ:ℂ≃ₜℂ)(z:ℂ):ℂ:=χ.symm ((max 1 ‖χ z‖⁻¹:ℝ) * χ z)

theorem actual_chart_radial_push_class (χ:ℂ≃ₜℂ){r:ℝ}(hr:1<r)
    {O:Set ℂ}(hAnn:∀z:ℂ,1/r<‖χ z‖→‖χ z‖≤1→z∈O)
    {a b:ℂ}{g:ℝ→ℂ}
    (G:FullPath ({z:ℂ|1/r<‖χ z‖}∩O) a b g)(ha:1≤‖χ a‖)(hb:1≤‖χ b‖):
    FullPath ({z:ℂ|1≤‖χ z‖}∩O) a b (chartPush χ∘g)∧
      Lnd O g (chartPush χ∘g):=by
  have r0:0<1/r:=by positivity
  let m:ℝ→ℂ→ℝ:=fun s z=>1+s*(max 1 ‖χ z‖⁻¹-1)
  let k:ℝ→ℂ→ℂ:=fun s z=>χ.symm ((m s z:ℂ)*χ z)
  have k0(z:ℂ):k 0 z=z:=by simp[k,m]
  have k1(z:ℂ):k 1 z=chartPush χ z:=by
    simp only[k,m,chartPush]
    congr 3
    ring
  have ko(s:ℝ)(z:ℂ)(hz:1≤‖χ z‖):k s z=z:=by
    simp only[k,m]
    rw[max_eq_left (inv_le_one_of_one_le₀ hz),sub_self,mul_zero,add_zero,ofReal_one,one_mul,Homeomorph.symm_apply_apply]
  have kn(s:ℝ)(hs:s∈I₁)(z:ℂ)(h1:1/r<‖χ z‖)(h2:‖χ z‖<1):
      ‖χ (k s z)‖=(1-s)*‖χ z‖+s:=by
    have p:0<‖χ z‖:=r0.trans h1
    have q:1≤‖χ z‖⁻¹:=(one_le_inv₀ p).2 h2.le
    have hm:0≤m s z:=by
      dsimp[m]
      rw[max_eq_right q]
      nlinarith[hs.1]
    simp only[k,Homeomorph.apply_symm_apply,norm_mul,Complex.norm_real,Real.norm_of_nonneg hm]
    simp only[m]
    rw[max_eq_right q]
    field_simp
    ring
  have kO(s:ℝ)(hs:s∈I₁)(z:ℂ)(hz:z∈{z:ℂ|1/r<‖χ z‖}∩O):k s z∈O:=by
    rcases le_or_gt 1 ‖χ z‖ with h1|h2
    · rw[ko s z h1];exact hz.2
    · have e:=kn s hs z hz.1 h2
      have hz1:1/r<‖χ z‖:=hz.1
      exact hAnn _ (by rw[e];nlinarith[hs.1,hs.2,mul_nonneg hs.1 (sub_nonneg.2 h2.le)])
        (by rw[e];nlinarith[hs.1,hs.2,mul_nonneg (sub_nonneg.2 hs.2) (sub_nonneg.2 h2.le)])
  have hC:ContinuousOn (fun q:ℝ×ℝ=>k q.1 (g q.2)) (I₁×ˢI₁):=by
    have h1:ContinuousOn (fun q:ℝ×ℝ=>χ (g q.2)) (I₁×ˢI₁):=χ.continuous.comp_continuousOn
      (G.1.comp continuous_snd.continuousOn (fun q hq=>hq.2))
    have h2:∀q∈I₁×ˢI₁,‖χ (g q.2)‖≠0:=fun q hq=>(r0.trans (G.2.1 hq.2).1).ne'
    refine χ.symm.continuous.comp_continuousOn (ContinuousOn.mul (continuous_ofReal.comp_continuousOn ?_) h1)
    exact continuousOn_const.add (continuousOn_fst.mul ((continuousOn_const.sup (h1.norm.inv₀ h2)).sub continuousOn_const))
  have hL:Lnd O g (chartPush χ∘g):=
    ⟨fun q=>k q.1 (g q.2),hC,fun q hq=>kO _ hq.1 _ (G.2.1 (landed_sub hq.2)),
      fun t ht=>⟨k0 _,k1 _⟩,
      fun s _=>by simp only[G.2.2.1,G.2.2.2];exact ⟨ko s a ha,ko s b hb⟩⟩
  refine ⟨⟨hL.right_path.1,?_,?_,?_⟩,hL⟩
  · intro t ht
    have hz:=G.2.1 ht
    refine ⟨?_,?_⟩
    · change 1≤‖χ (chartPush χ (g t))‖
      rw[←k1]
      rcases le_or_gt 1 ‖χ (g t)‖ with h1|h2
      · rwa[ko 1 _ h1]
      · rw[kn 1 oI _ hz.1 h2];linarith
    · change chartPush χ (g t)∈O
      rw[←k1]
      exact kO 1 oI _ hz
  · simp only[Function.comp_apply,G.2.2.1,←k1]
    exact ko 1 a ha
  · simp only[Function.comp_apply,G.2.2.2,←k1]
    exact ko 1 b hb

end GeneralMultibrot.ActualB13LandedPathClass
