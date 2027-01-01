/-
Private general-degree Multibrot. Local ordinary-circle neighborhood
at any exact real ideal mark of an actual AF, reflected univalent
logarithm. Gives a continuous inverse on the ENTIRE small round
neighborhood (including unit-circle arc) in the chosen real deck,
and exact physical projection on its exterior half. This realizes a
true tiny marked crosscut without any physical boundary extension.
-/
module
public import GeneralMultibrot.CanonicalActualMarkRayCoverTransport

@[expose] public section
open Set Filter Topology Metric Complex Function
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.ExteriorWinding (exterior)
set_option maxHeartbeats 1800000

/-- A neighborhood of a genuine unit phase lifts continuously into
one fixed real ideal coordinate chart. On the circle the image is
real, on the exterior it is in the genuine lower strip, and the
physical exterior chart is recovered exactly. -/
theorem actual_local_ordinary_mark_inverse {K Y : Set ℂ} {φ θ P : ℂ→ℂ} {h : ℝ}
    {N : Filter ℂ} (E : ExteriorPair K φ θ) (hYK : Y⊆Kᶜ) (A : AF Y N P h)
    (R : ReflectedOrdinaryEnd θ P h) (x : ℝ) :
    ∃ ε>0,∃ g : ℂ→ℂ,ContinuousOn g (ball (R.axisPhase x) ε)∧
      g (R.axisPhase x)=(x:ℂ)∧
      (∀ w∈ball (R.axisPhase x) ε,|(g w).re-x|<1/4)∧
      (∀ w∈ball (R.axisPhase x) ε,‖w‖=1→(g w).im=0∧R.axisPhase (g w).re=w)∧
      ∀ w∈ball (R.axisPhase x) ε,(w∈exterior) → g w∈S h∧P (g w)=φ w := by
  let q := R.axisPhase x
  have hqN : ‖q‖=1 := R.axisPhase_norm x
  have hq : q≠0 := norm_ne_zero_iff.mp (by rw [hqN];norm_num)
  let B := idealBand R.ρ
  let V := R.L '' B
  let G := invFunOn R.L B
  have hV : IsOpen V := TauCeti.isOpen_image_of_differentiableOn_of_injOn
    (idealBand_open _) R.Ld R.Li
  obtain ⟨hGL,Gd⟩ := GeneralMultibrot.CanonicalQuadCore.inv_holo (idealBand_open _) R.Ld R.Li
  have hx : (x:ℂ)∈B := R.axis_mem x
  have hy : (R.b x:ℂ)*I∈V := ⟨x,hx,R.ax x⟩
  have hGx : G ((R.b x:ℂ)*I)=x := by rw [←R.ax x];exact R.Li.leftInvOn_invFunOn hx
  let M : ℂ→ℂ := fun w=>(R.b x:ℂ)*I+log (w/q)
  have hM0 : M q=(R.b x:ℂ)*I := by simp [M,hq]
  have hRatio : Continuous (fun w : ℂ=>w/q) := continuous_id.div_const _
  have hLog : ContinuousAt (fun w : ℂ=>log (w/q)) q := by
    have h := (continuousAt_clog (Or.inl (show (0:ℝ)<(1:ℂ).re by simp))).tendsto.comp
      (show Tendsto (fun w:ℂ=>w/q) (𝓝 q) (𝓝 (1:ℂ)) by
        have h := (hRatio.continuousAt (x:=q)).tendsto
        rwa [div_self hq] at h)
    change Tendsto (fun w:ℂ=>log (w/q)) (𝓝 q) (𝓝 (log 1)) at h
    change Tendsto (fun w:ℂ=>log (w/q)) (𝓝 q) (𝓝 (log (q/q)))
    rwa [div_self hq]
  have hMc : ContinuousAt M q := continuousAt_const.add hLog
  have hMC : Tendsto M (𝓝 q) (𝓝 ((R.b x:ℂ)*I)) := by simpa [hM0] using hMc.tendsto
  let g := G∘M
  have hg0 : g q=(x:ℂ) := by dsimp [g];rw [hM0,hGx]
  have hg : ContinuousAt g q := by
    change ContinuousAt (G∘M) q
    have hGD : ContinuousAt G (M q) := by
      rw [hM0]
      exact Gd.continuousOn.continuousAt (hV.mem_nhds hy)
    exact hGD.comp hMc
  have hMv : ∀ᶠ w in 𝓝 q,M w∈V := hMC.eventually (hV.mem_nhds hy)
  have hRpos : Tendsto (fun w:ℂ=>(w/q).re) (𝓝 q) (𝓝 1) := by
    have ht := ((continuous_re.comp hRatio).continuousAt (x:=q)).tendsto
    simpa [div_self hq,Function.comp_def] using ht
  have hPos : ∀ᶠ w in 𝓝 q,0<(w/q).re :=
    hRpos.eventually (lt_mem_nhds zero_lt_one)
  have hNear : ∀ᶠ w in 𝓝 q,|(g w).re-x|<1/4 :=
    by
      have hGc : Tendsto (fun w:ℂ=>|(g w).re-x|) (𝓝 q) (𝓝 (0:ℝ)) := by
        have hc : ContinuousAt (fun w:ℂ=>|(g w).re-x|) q :=
          ((continuous_re.continuousAt.comp hg).sub (continuousAt_const (y:=x))).abs
        have hh := hc.tendsto
        simpa [Function.comp_def,hg0] using hh
      exact hGc.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨ε,hε,hBall⟩ := Metric.mem_nhds_iff.mp (hMv.and (hPos.and hNear))
  have hMsub : MapsTo M (ball q ε) V := fun w hw=>(hBall hw).1
  have hMcont : ContinuousOn M (ball q ε) := by
    intro w hw
    have hLogw : ContinuousAt (fun v:ℂ=>log (v/q)) w := by
      have hh := (continuousAt_clog (Or.inl (show 0<(w/q).re from (hBall hw).2.1))).tendsto.comp
        (hRatio.continuousAt (x:=w)).tendsto
      exact hh
    have hc : ContinuousAt M w := continuousAt_const.add hLogw
    exact hc.continuousWithinAt
  have hgc : ContinuousOn g (ball q ε) := Gd.continuousOn.comp hMcont hMsub
  have hExp {w : ℂ} (hw : w∈ball q ε) : exp (M w)=w := by
    have hw' : w/q≠0 := fun he=>by have hh := (hBall hw).2.1;rw [he,zero_re] at hh;exact (lt_irrefl _) hh
    dsimp [M];rw [exp_add,exp_log hw']
    change q*(w/q)=w
    field_simp
  have hG {w : ℂ} (hw : w∈ball q ε) : g w∈B∧R.L (g w)=M w := hGL _ (hMsub hw)
  refine ⟨ε,hε,g,hgc,hg0,fun w hw=>(hBall hw).2.2,?_,?_⟩
  · intro w hw hW
    have hRe : (M w).re=0 := by
      have he := congrArg norm (hExp hw)
      rw [norm_exp,hW,←Real.exp_zero] at he
      exact Real.exp_injective he
    have hgi : (g w).im=0 := by
      by_contra hn
      rcases lt_or_gt_of_ne hn with h|h
      · have hh := R.Ln _ (hG hw).1 h
        rw [(hG hw).2,hRe] at hh
        exact (lt_irrefl _) hh
      · have hgρ : g w∈S R.ρ := ⟨h,(hG hw).1.2⟩
        have hh := R.lpos _ (R.low_mem hgρ)
        rw [←R.Le hgρ,(hG hw).2,hRe] at hh
        exact (lt_irrefl _) hh
    have he : g w=((g w).re:ℂ) := by apply Complex.ext <;> simp [hgi]
    refine ⟨hgi,?_⟩
    change exp ((R.b (g w).re:ℂ)*I)=w
    rw [←R.ax,←he,(hG hw).2,hExp hw]
  · intro w hw hW
    have hRe : 0<(M w).re := by
      rw [←Real.one_lt_exp_iff,←norm_exp,hExp hw]
      exact hW
    have hz := R.positive_image_inverse (hG hw).1 (hG hw).2 hRe
    have hS := R.low_mem hz
    refine ⟨hS,?_⟩
    have he : θ (P (g w))=w := by rw [←R.le _ hS,←R.Le hz,(hG hw).2,hExp hw]
    rw [←E.right _ (hYK (A.maps hS)),he]

end GeneralMultibrot.CanonicalFullContinuum
