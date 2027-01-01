/- Continuous closed external ray family on the compact unit-height
cylinder at an arbitrary fixed actual superattracting center. The
zero-height extension is justified by the verified uniform landing. -/
module
public import GeneralMultibrot.CenterDynamicalLC
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped unitInterval
open GeneralMultibrot.CenterDynamicalLC GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.DynamicalRays
namespace GeneralMultibrot.ActualMotionQuasisymmetry
set_option maxHeartbeats 1800000

theorem actual_center_closed_ray_family {d p:ℕ}(hd:2≤d){c:ℂ}(hc:IsCenter d c p):
    ∃ F:sphere (0:ℂ) 1×unitInterval→ℂ,Continuous F∧
      (∀u:sphere (0:ℂ) 1,∀h:unitInterval,0<(h:ℝ)→
        F (u,h)=rayPt (fun q=>globalChi d hd q.1 q.2) c u h)∧
      (∀u:sphere (0:ℂ) 1,F (u,0)∈frontier (filledJuliaSet d c))∧
      (∀u:sphere (0:ℂ) 1,Tendsto (rayPt (fun q=>globalChi d hd q.1 q.2) c u) (𝓝[>]0) (𝓝 (F (u,0)))):=by
  obtain ⟨_,L,hL,hRan,hNear⟩:=center_dynamical_local_connectivity hd hc
  let S:=sphere (0:ℂ) 1
  let χ:ℂ × ℂ → ℂ:=fun q=>globalChi d hd q.1 q.2
  let G:S×unitInterval→ℂ:=fun q=>rayPt χ c q.1 q.2
  let F:S×unitInterval→ℂ:=fun q=>if 0<(q.2:ℝ) then G q else L q.1
  let P:Set (S×unitInterval):={q|0<(q.2:ℝ)}
  have hPo:IsOpen P:=isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd)
  have hInput:Continuous (fun q:S×unitInterval=>(c,(Real.exp (q.2:ℝ):ℂ)*(q.1:ℂ))):=by fun_prop
  have hGc:ContinuousOn G P:=(globalChart d hd).chi_cont.comp hInput.continuousOn
    (fun q hq=>ray_target hd hc.mem_multibrotSet (mem_sphere_zero_iff_norm.1 q.1.property) hq)
  have hFc:ContinuousOn F P:=hGc.congr (fun q hq=>if_pos hq)
  have hF:Continuous F:=by
    rw [continuous_iff_continuousAt]
    intro q
    by_cases hq:0<(q.2:ℝ)
    · exact hFc.continuousAt (hPo.mem_nhds hq)
    · have hq0:(q.2:ℝ)=0:=le_antisymm (le_of_not_gt hq) q.2.2.1
      apply Metric.continuousAt_iff.2
      intro ε hε
      obtain ⟨r,hr,hR⟩:=hNear (ε/2) (half_pos hε)
      obtain ⟨r',hr',hR'⟩:=Metric.continuousAt_iff.mp (hL.continuousAt (x:=q.1)) (ε/2) (half_pos hε)
      refine ⟨min r r',lt_min hr hr',?_⟩
      intro q' hdist
      rw [Prod.dist_eq,max_lt_iff] at hdist
      have hPhase:dist q'.1 q.1<r':=hdist.1.trans_le (min_le_right _ _)
      have hHeight:(q'.2:ℝ)<r:=by
        have hh:=hdist.2.trans_le (min_le_left _ _)
        change dist (q'.2:ℝ) (q.2:ℝ)<r at hh
        rwa [Real.dist_eq,hq0,sub_zero,abs_of_nonneg q'.2.2.1] at hh
      have hLand:dist (L q'.1) (L q.1)<ε/2:=hR' hPhase
      have hFq:F q=L q.1:=if_neg hq
      by_cases hq':0<(q'.2:ℝ)
      · have hG:dist (G q') (L q'.1)<ε/2:=hR q'.1 q'.2 ⟨hq',hHeight⟩
        have hFq':F q'=G q':=if_pos hq'
        rw [hFq,hFq']
        exact (dist_triangle _ _ _).trans_lt (by linarith only [hG,hLand])
      · have hFq':F q'=L q'.1:=if_neg hq'
        rw [hFq,hFq']
        linarith only [hLand,hε]
  refine ⟨F,hF,?_,?_,?_⟩
  · intro u h hh
    exact if_pos hh
  · intro u
    have h:L u∈frontier (filledJuliaSet d c):=hRan ▸ mem_range_self u
    simpa [F] using h
  · intro u
    have hF0:F (u,0)=L u:=if_neg (by norm_num)
    rw [hF0,Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ,hδ,hN⟩:=hNear ε hε
    filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
    exact hN u t ht

/-- Height multiplication produces a continuous compact family of all
subsegments of the closed rays, including the actual landing point. -/
def mulHeight (h t:unitInterval):unitInterval:=
  ⟨(h:ℝ)*(t:ℝ),mul_nonneg h.2.1 t.2.1,
    (mul_le_of_le_one_right h.2.1 t.2.2).trans h.2.2⟩

lemma continuous_mulHeight {X:Type*}[TopologicalSpace X]
    {f g:X→unitInterval}(hf:Continuous f)(hg:Continuous g):Continuous (fun x=>mulHeight (f x) (g x)) := by
  unfold mulHeight
  exact ((continuous_subtype_val.comp hf).mul (continuous_subtype_val.comp hg)).subtype_mk _

end GeneralMultibrot.ActualMotionQuasisymmetry
