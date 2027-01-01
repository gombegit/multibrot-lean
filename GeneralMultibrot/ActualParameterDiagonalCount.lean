/- Direct count of diagonal zeros of the actual first motion, with
physical boundary exclusion. This avoids a second lifted holomorphic
motion. The normalized Riemann chart is only for the elementary
counting lemma; its existence is proved from true puzzle geometry. -/
module
public import GeneralMultibrot.ActualMovingZeroCount
public import GeneralMultibrot.ActualParameterGraphLift
public import GeneralMultibrot.ActualParameterMotionTransversal
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.Slod GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.ActualMovingZeroCount
namespace GeneralMultibrot.ActualParameterDiagonalCount
set_option maxHeartbeats 2200000

def diagonal {U:Set ℂ}{a:ℂ}(D:DiskCoordinates U a)(M:Motion)(p:ℂ→ℂ)(x c:ℂ):ℂ:=
  p c-M.H (D.ψ c) x

theorem diagonal_differentiableOn {U:Set ℂ}{a:ℂ}(D:DiskCoordinates U a)(M:Motion)
    {p:ℂ→ℂ}(hp:DifferentiableOn ℂ p U)(x:ℂ):
    DifferentiableOn ℂ (diagonal D M p x) U:=
  hp.sub ((M.hol x).comp D.ψd D.ψb.mapsTo)

theorem diagonal_joint_continuousOn {U:Set ℂ}{a:ℂ}(D:DiskCoordinates U a)(M:Motion)
    {p:ℂ→ℂ}(hp:ContinuousOn p U):
    ContinuousOn (fun z:ℂ × ℂ=>diagonal D M p z.1 z.2) (univ×ˢU):=by
  have hMap:MapsTo (fun z:ℂ × ℂ=>(D.ψ z.2,z.1)) (univ×ˢU) (ball 0 1×ˢuniv):=
    fun z hz=>⟨D.ψb.mapsTo hz.2,mem_univ _⟩
  have hsnd:MapsTo (fun z:ℂ × ℂ=>z.2) (univ×ˢU) U:=fun z hz=>hz.2
  have hψ:ContinuousOn (fun z:ℂ × ℂ=>(D.ψ z.2,z.1)) (univ×ˢU):=
    (D.ψd.continuousOn.comp continuousOn_snd hsnd).prodMk continuousOn_fst
  exact (hp.comp continuousOn_snd hsnd).sub (M.cont.comp hψ hMap)

/-- A connected family of genuine diagonal functions preserves
"at most one zero, and only simple" once frontier exclusion prevents
zeros from escaping the physical parameter domain. -/
theorem actual_diagonal_count_const {U V Ω:Set ℂ}{a v₀:ℂ}
    (hUo:IsOpen U)(D:DiskCoordinates U a)(M:Motion)
    (hVo:IsOpen V)(hVs:IsSimplyConnected V)(hVb:Bornology.IsBounded V)(hv₀:v₀∈V)
    (hCl:closure V⊆U)(hΩ:IsPreconnected Ω)
    {p:ℂ→ℂ}(hp:DifferentiableOn ℂ p U)
    (hFront:∀x∈Ω,∀c∈frontier V,diagonal D M p x c≠0)
    {x₀:ℂ}(hx₀:x₀∈Ω)(hOne:One (diagonal D M p x₀) V)
    {x:ℂ}(hx:x∈Ω):
    One (diagonal D M p x) V:=by
  obtain ⟨C⟩:=actual_disk_coordinates hVo hVs hVb hv₀
  let B:=ball (0:ℂ) 1
  let G:ℂ→ℂ→ℂ:=fun x w=>diagonal D M p x (C.φ w)
  have hVU:V⊆U:=subset_closure.trans hCl
  have hGall:∀x,DifferentiableOn ℂ (G x) B:=fun x=>
    (diagonal_differentiableOn D M hp x).comp C.φd (fun w hw=>hVU (C.φb.mapsTo hw))
  have hjoint:=diagonal_joint_continuousOn D M hp.continuousOn
  have hGcont:ContinuousOn (fun z:ℂ × ℂ=>G z.1 z.2) (Ω×ˢB):=by
    have hsnd:MapsTo (fun z:ℂ × ℂ=>z.2) (Ω×ˢB) B:=fun z hz=>hz.2
    exact hjoint.comp (continuousOn_fst.prodMk (C.φd.continuousOn.comp continuousOn_snd hsnd))
      (fun z hz=>⟨mem_univ _,hVU (C.φb.mapsTo hz.2)⟩)
  have hGrad(y:ℂ)(w:ℂ)(hw:w∈B):
      deriv (G y) w=deriv (diagonal D M p y) (C.φ w)*deriv C.φ w:=by
    have h1:HasDerivAt C.φ (deriv C.φ w) w:=(C.φd.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
    have h2:HasDerivAt (diagonal D M p y) (deriv (diagonal D M p y) (C.φ w)) (C.φ w):=
      ((diagonal_differentiableOn D M hp y).differentiableAt (hUo.mem_nhds (hVU (C.φb.mapsTo hw)))).hasDerivAt
    exact (h2.comp w h1).deriv
  have hDeriv(w:ℂ)(hw:w∈B):deriv C.φ w≠0:=
    ProperExterior.deriv_ne_zero_of_injOn isOpen_ball C.φd C.φb.injOn hw
  have hOne0:One (G x₀) B:=by
    refine ⟨?_,?_⟩
    · intro w hw w' hw' h0 h0'
      apply C.φb.injOn hw hw'
      exact hOne.1 (C.φ w) (C.φb.mapsTo hw) (C.φ w') (C.φb.mapsTo hw') h0 h0'
    · intro w hw h0
      rw [hGrad x₀ w hw]
      exact mul_ne_zero (hOne.2 _ (C.φb.mapsTo hw) h0) (hDeriv w hw)
  have hTrap:∀y∈Ω,∃ρ<1,∀ᶠ y' in 𝓝[Ω] y,∀w∈B,G y' w=0→‖w‖<ρ:=by
    intro y hy
    by_contra! hcon
    have hseq:∀n:ℕ,∃y'∈Ω,∃w∈B,dist y' y<1/((n:ℝ)+1)∧G y' w=0∧1-1/((n:ℝ)+1)≤‖w‖:=by
      intro n
      have hε:0<1/((n:ℝ)+1):=by positivity
      obtain ⟨y',⟨w,hw,hzero,hsize⟩,hy',hdist⟩:=
        ((hcon (1-1/((n:ℝ)+1)) (by linarith)).and_eventually
          (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds y hε)))).exists
      exact ⟨y',hy',w,hw,hdist,hzero,hsize⟩
    choose z hz w hw hzy hzero hsize using hseq
    have hCpt:IsCompact (closure V):=hVb.isCompact_closure
    obtain ⟨c,hc,s,hs,hlim⟩:=hCpt.tendsto_subseq (fun n=>subset_closure (C.φb.mapsTo (hw n)))
    have h0:Tendsto (fun n:ℕ=>1/((n:ℝ)+1)) atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
    have hzl:Tendsto (fun n=>z (s n)) atTop (𝓝 y):=by
      rw [tendsto_iff_dist_tendsto_zero]
      exact squeeze_zero (fun _=>dist_nonneg) (fun n=>(hzy (s n)).le) (h0.comp hs.tendsto_atTop)
    by_cases hcv:c∈V
    · have hψlim:Tendsto (fun n=>C.ψ (C.φ (w (s n)))) atTop (𝓝 (C.ψ c)):=
        ((C.ψd.continuousOn.continuousAt (hVo.mem_nhds hcv)).tendsto).comp hlim
      have hNorm:Tendsto (fun n=>‖w (s n)‖) atTop (𝓝 ‖C.ψ c‖):=
        (hψlim.congr (fun n=>C.right _ (hw (s n)))).norm
      have hLower:Tendsto (fun n=>1-1/((s n:ℝ)+1)) atTop (𝓝 1):=by
        simpa only [sub_zero,Function.comp_def] using (h0.comp hs.tendsto_atTop).const_sub (1:ℝ)
      have hBad:1≤‖C.ψ c‖:=le_of_tendsto_of_tendsto' hLower hNorm fun n=>hsize (s n)
      exact (not_lt_of_ge hBad) (mem_ball_zero_iff.1 (C.ψb.mapsTo hcv))
    · have hcFr:c∈frontier V:=by rw [hVo.frontier_eq];exact ⟨hc,hcv⟩
      have hcU:c∈U:=hCl hc
      have hjointAt:ContinuousWithinAt (fun z:ℂ × ℂ=>diagonal D M p z.1 z.2) (univ×ˢU) (y,c):=
        hjoint (y,c) ⟨mem_univ _,hcU⟩
      have hOpen:IsOpen ((univ:Set ℂ)×ˢU):=isOpen_univ.prod hUo
      have hLimPair:Tendsto (fun n=>(z (s n),C.φ (w (s n)))) atTop (𝓝 (y,c)):=
        hzl.prodMk_nhds hlim
      have hLim:=((hjointAt.continuousAt (hOpen.mem_nhds ⟨mem_univ _,hcU⟩)).tendsto).comp hLimPair
      have he:(fun n=>diagonal D M p (z (s n)) (C.φ (w (s n))))=ᶠ[atTop](fun _=>0):=
        Eventually.of_forall fun n=>hzero (s n)
      have hL:Tendsto (fun _ : ℕ => (0:ℂ)) atTop (𝓝 (diagonal D M p y c)):=hLim.congr' he
      exact hFront y hy c hcFr (tendsto_nhds_unique hL tendsto_const_nhds)
  have hOneG:One (G x) B:=count_const hΩ hGcont (fun y _=>hGall y) hTrap hx₀ hOne0 hx
  refine ⟨?_,?_⟩
  · intro c hc c' hc' h0 h0'
    have h1:G x (C.ψ c)=0:=by change diagonal D M p x (C.φ (C.ψ c))=0;rw [C.left c hc];exact h0
    have h2:G x (C.ψ c')=0:=by change diagonal D M p x (C.φ (C.ψ c'))=0;rw [C.left c' hc'];exact h0'
    exact C.ψb.injOn hc hc' (hOneG.1 _ (C.ψb.mapsTo hc) _ (C.ψb.mapsTo hc') h1 h2)
  · intro c hc h0 he
    have h1:G x (C.ψ c)=0:=by change diagonal D M p x (C.φ (C.ψ c))=0;rw [C.left c hc];exact h0
    apply hOneG.2 _ (C.ψb.mapsTo hc) h1
    rw [hGrad x _ (C.ψb.mapsTo hc),C.left c hc,he,zero_mul]

end GeneralMultibrot.ActualParameterDiagonalCount
