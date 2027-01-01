/-
Actual preperiodic outer ray access through one genuine old hybrid
chart. All finite source return tails are placed inside its true
conjugacy neighborhood, so the actual model finite iterate equation
holds. The rigorous analytic preperiodic access lift then identifies
both model ray landings and exact phase powers.
-/
module
public import GeneralMultibrot.ActualInvariantPreperiodicAccess
public import GeneralMultibrot.ActualHybridPeriodicAccess

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualLandingPhasePeriod
open GeneralMultibrot.ActualInvariantPreperiodicAccess
noncomputable section
namespace GeneralMultibrot.ActualHybridPreperiodicAccess
set_option maxHeartbeats 2100000

/-- A true finite-return physical ray tail in an old little filled set
lies in the open hybrid neighborhood for every intermediate return.
This gives exact model conjugacy for every iterate in the finite range.
The transformed tail lies in the exterior of the model filled set. -/
theorem actual_hybrid_exterior_ray_tail {d n k:ℕ} (hd:2≤d) (hn:0<n)
    {c a:ℂ} (hc:c∈multibrotSet d) (ha:a∈multibrotSet d) (L:LittleReturn d c n)
    {J:ℂ→ℂ} {V0:Set ℂ} (hJc:ContinuousOn J L.V) (hJi:InjOn J L.V)
    (hVo:IsOpen V0) (hKV:littleFill L⊆V0) (hVU:V0⊆L.U)
    (hConj:∀z∈V0,J ((criticalIter d c)^[n] z)=criticalIter d a (J z))
    (hImg:J '' littleFill L=filledJuliaSet d a)
    {b u:ℂ} (hb:b∈littleFill L) (hu:‖u‖=1)
    (hRay:Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c u) (𝓝[>] 0) (𝓝 b)) :
    let R:=rayPt (fun p=>globalChi d hd p.1 p.2) c u
    ∃ r>0,ContinuousOn (J∘R) (Ioo 0 r) ∧
      (∀t∈Ioo 0 r,J (R t)∉filledJuliaSet d a) ∧
      Tendsto (J∘R) (𝓝[>] 0) (𝓝 (J b)) ∧
      ∀t∈Ioo 0 r,∀i≤k,(criticalIter d a)^[i] (J (R t))=J (((criticalIter d c)^[n])^[i] (R t)) := by
  let F:=(criticalIter d c)^[n]
  let g:=criticalIter d a
  let R:=rayPt (fun p=>globalChi d hd p.1 p.2) c u
  have hUV:L.U⊆L.V := subset_closure.trans L.closureIn
  have hbV:b∈L.V := hUV (hVU (hKV hb))
  have hKs:littleFill L⊆filledJuliaSet d c := by
    intro w hw
    exact littleCycle_subset_filled hn L (mem_littleCycle.2 ⟨0,hn,w,hw,rfl⟩)
  have hBk:∀i:ℕ,F^[i] b∈littleFill L := by
    intro i j
    rw [←Function.iterate_add_apply]
    exact hb _
  have hFC:Continuous F := return_continuous d c n
  have hRC:ContinuousOn R (Ioi 0) := continuousOn_ray hd (globalChart d hd) hc hu
  have hEv:∀ᶠ t in 𝓝[>] (0:ℝ),∀ i∈Finset.range (k+1),F^[i] (R t)∈V0 := by
    apply (eventually_all_finset _).2
    intro i _
    have hLim := ((hFC.iterate i).continuousAt.tendsto (x:=b)).comp hRay
    exact hLim.eventually (hVo.mem_nhds (hKV (hBk i)))
  obtain ⟨r,hr,hr'⟩:=mem_nhdsGT_iff_exists_Ioo_subset.mp hEv
  have hSmall:∀t∈Ioo (0:ℝ) r,∀i≤k,F^[i] (R t)∈V0 :=
    fun t ht i hi=>hr' ht i (Finset.mem_range.mpr (by omega))
  have hRT:∀t∈Ioo (0:ℝ) r,R t∈V0 := by intro t ht;simpa using hSmall t ht 0 (Nat.zero_le _)
  have hγ:ContinuousOn (J∘R) (Ioo 0 r) := hJc.comp (hRC.mono Ioo_subset_Ioi_self)
    (fun t ht=>hUV (hVU (hRT t ht)))
  have hOut:∀t∈Ioo 0 r,J (R t)∉filledJuliaSet d a := by
    intro t ht hK
    rw [←hImg] at hK
    obtain ⟨z,hz,he⟩:=hK
    have heq:=hJi (hUV (littleFill_subset_U L hz)) (hUV (hVU (hRT t ht))) he
    have hRin:R t∈filledJuliaSet d c:=heq ▸ hKs hz
    exact ray_not_mem_filledJulia hd (globalChart d hd) hc hu ht.1 hRin
  have hRV:Tendsto R (𝓝[>] 0) (𝓝[L.V] b) := tendsto_nhdsWithin_iff.2
    ⟨hRay,hEv.mono fun _ ht=>hUV (hVU (by simpa using ht 0 (Finset.mem_range.mpr (by omega:0<k+1))))⟩
  have hJlim:Tendsto J (𝓝[L.V] b) (𝓝 (J b)) := hJc b hbV
  have hLim:Tendsto (J∘R) (𝓝[>] 0) (𝓝 (J b)) := hJlim.comp hRV
  refine ⟨r,hr,hγ,hOut,hLim,?_⟩
  intro t ht i
  induction i with
  | zero=>intro _;rfl
  | succ i ih=>
    intro hi
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih (by omega)]
    exact (hConj _ (hSmall t ht i (by omega))).symm

/-- Actual all-degree preperiodic phase transfer through the true old
hybrid map. A ray becoming periodic after m old returns with relative
period q yields an actual model ray becoming periodic after m model
steps, with the same endpoint under the chart, actual full circular
limiting phase and exact m-fold intrinsic phase image. -/
theorem hybrid_preperiodic_ray_transfer {d n m q:ℕ} (hd:2≤d) (hn:0<n) (hq:0<q)
    {c a:ℂ} (hc:c∈multibrotSet d) (ha:a∈multibrotSet d) (L:LittleReturn d c n)
    {J:ℂ→ℂ} {V0:Set ℂ} (hJc:ContinuousOn J L.V) (hJi:InjOn J L.V)
    (hVo:IsOpen V0) (hKV:littleFill L⊆V0) (hVU:V0⊆L.U)
    (hConj:∀z∈V0,J ((criticalIter d c)^[n] z)=criticalIter d a (J z))
    (hImg:J '' littleFill L=filledJuliaSet d a)
    {b u:ℂ} (hb:b∈littleFill L) (hu:‖u‖=1)
    (huPer:u^(d^(n*(m+q)))=u^(d^(n*m)))
    (hRay:Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c u) (𝓝[>] 0) (𝓝 b)) :
    ∃ p v:ℂ,‖p‖=1 ∧ ‖v‖=1 ∧ p^(d^m)=v ∧ v^(d^q)=v ∧
      Tendsto (fun t=>globalPhi d hd a (J (rayPt (fun p=>globalChi d hd p.1 p.2) c u t))) (𝓝[>] 0) (𝓝 p) ∧
      Tendsto (fun t=>globalPhi d hd a (J (rayPt (fun p=>globalChi d hd p.1 p.2) c (u^(d^(n*m))) t))) (𝓝[>] 0) (𝓝 v) ∧
      Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a p) (𝓝[>] 0) (𝓝 (J b)) ∧
      Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a v) (𝓝[>] 0) (𝓝 (J (((criticalIter d c)^[n])^[m] b))) := by
  let f:=criticalIter d c
  let F:=f^[n]
  let g:=criticalIter d a
  let y:=F^[m] b
  let w:=u^(d^(n*m))
  have hy:y∈littleFill L := by intro j;change F^[j] (F^[m] b)∈L.U;rw [←Function.iterate_add_apply];exact hb _
  have hw:‖w‖=1 := by simp [w,norm_pow,hu]
  have hwPer:w^(d^(n*q))=w := by
    dsimp [w]
    rw [←pow_mul,←pow_add,←Nat.mul_add,huPer]
  have hwRay:Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c w) (𝓝[>] 0) (𝓝 y) := by
    have hh:=image_ray_lands hd (globalChart d hd) hc hu (n*m) hRay
    have he:f^[n*m] b=y := by dsimp [y,F];rw [Function.iterate_mul]
    change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c w) (𝓝[>] 0) (𝓝 (f^[n*m] b)) at hh
    rwa [he] at hh
  let R:=rayPt (fun p=>globalChi d hd p.1 p.2) c u
  let S:=rayPt (fun p=>globalChi d hd p.1 p.2) c w
  obtain ⟨r0,hr0,hγ,hOut,hγLim,hγStep⟩:=actual_hybrid_exterior_ray_tail hd hn (k:=m) hc ha L hJc hJi hVo hKV hVU hConj hImg hb hu hRay
  obtain ⟨r,hr,hΓ,hOutΓ,hΓLim,hΓStep⟩:=actual_hybrid_exterior_ray_tail hd hn (k:=q) hc ha L hJc hJi hVo hKV hVU hConj hImg hy hw hwRay
  let D:ℝ:=(d:ℝ)^(n*m)
  let T:ℝ:=(d:ℝ)^(n*q)
  have hD:0<D := by dsimp [D];positivity
  have hT:1<T := by dsimp [T];exact one_lt_pow₀ (by exact_mod_cast (show 1<d by omega)) (Nat.mul_ne_zero hn.ne' hq.ne')
  have hMapΓ:∀t∈Ioo 0 (r/T),g^[q] (J (S t))=J (S (T*t)) := by
    intro t ht
    have ht':t∈Ioo 0 r := ⟨ht.1,ht.2.trans (div_lt_self hr hT)⟩
    have he:F^[q] (S t)=S (T*t) := by
      dsimp [F,f];rw [←Function.iterate_mul]
      have hh:=map_iterate_ray hd (globalChart d hd) hc hw ht.1 (n*q)
      rw [hwPer] at hh
      exact hh
    rw [hΓStep t ht' q le_rfl]
    exact congrArg J he
  have hMap:∀ᶠ t in 𝓝[>] (0:ℝ),g^[m] (J (R t))=J (S (D*t)) := by
    filter_upwards [Ioo_mem_nhdsGT hr0] with t ht
    have he:F^[m] (R t)=S (D*t) := by
      dsimp [F,f];rw [←Function.iterate_mul]
      exact map_iterate_ray hd (globalChart d hd) hc hu ht.1 (n*m)
    rw [hγStep t ht m le_rfl]
    exact congrArg J he
  exact actual_preperiodic_access_lifts hd hq ha hr0 hr hT hD hγ hΓ hOut hOutΓ hMapΓ hγLim hΓLim hMap

end GeneralMultibrot.ActualHybridPreperiodicAccess
