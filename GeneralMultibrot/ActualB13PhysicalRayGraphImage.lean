/- True marked old-ray graph transport: the given exterior
comparison maps every entire actual ray with one selected
physical phase, including its landing point by continuity.
A shared union of physical phases, plus equality of high
external coordinates, therefore maps the ENTIRE old cut
graph and each its actual marked connected component.
No image of little Julia continua is used. -/
module
public import GeneralMultibrot.ActualB13LocalRayConjugacyCore
public import GeneralMultibrot.RepellingAccessLifts
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex Metric
open GeneralMultibrot GeneralMultibrot.DynamicalRays GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.RepellingAccessibility GeneralMultibrot.RationalRayLanding
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2200000

theorem actual_full_ray_landing_image {d:ℕ}(hd:2≤d){a b x y u:ℂ}
    (F:ℂ→ℂ)(hF:Continuous F)
    (hX:Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a u) (𝓝[>]0) (𝓝 x))
    (hY:Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) b u) (𝓝[>]0) (𝓝 y))
    (hRay:∀t:ℝ,0<t→F (rayPt (fun p=>globalChi d hd p.1 p.2) a u t)=
      rayPt (fun p=>globalChi d hd p.1 p.2) b u t):F x=y:=by
  apply tendsto_nhds_unique ?_ hY
  exact ((hF.tendsto x).comp hX).congr' (by
    filter_upwards[self_mem_nhdsWithin] with t ht
    exact hRay t ht)

/-- This cut is written without importing any of the later old-star
API: literal union over all REAL landed ray phases at the selected
actual vertices. It is definitionally oldCuts in that API. -/
theorem actual_full_physical_cut_image {d:ℕ}(hd:2≤d){a b:ℂ}{X Y:Set ℂ}
    (F:ℂ≃ₜℂ)
    (hPhases:∀u:ℂ,(∃x∈X,‖u‖=1∧Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a u) (𝓝[>]0) (𝓝 x))↔
      (∃y∈Y,‖u‖=1∧Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) b u) (𝓝[>]0) (𝓝 y)))
    (hRay:∀u:ℂ,(∃x∈X,‖u‖=1∧Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a u) (𝓝[>]0) (𝓝 x))→
      ∀t:ℝ,0<t→F (rayPt (fun p=>globalChi d hd p.1 p.2) a u t)=
        rayPt (fun p=>globalChi d hd p.1 p.2) b u t):
    F '' (⋃x∈X,⋃u∈{u:ℂ|‖u‖=1∧Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a u)
      (𝓝[>]0) (𝓝 x)},{x}∪rayPt (fun p=>globalChi d hd p.1 p.2) a u '' Ioi 0)=
      ⋃y∈Y,⋃u∈{u:ℂ|‖u‖=1∧Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) b u)
        (𝓝[>]0) (𝓝 y)},{y}∪rayPt (fun p=>globalChi d hd p.1 p.2) b u '' Ioi 0 :=by
  apply subset_antisymm
  · rintro _ ⟨z,hz,rfl⟩
    obtain ⟨x,hx,hzx⟩:=mem_iUnion₂.1 hz
    obtain ⟨u,hu,hzu⟩:=mem_iUnion₂.1 hzx
    have hu':∃x∈X,‖u‖=1∧Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a u) (𝓝[>]0) (𝓝 x):=
      ⟨x,hx,hu⟩
    obtain ⟨y,hy,hYu,hY⟩:=(hPhases u).1 hu'
    have hL:=actual_full_ray_landing_image hd F F.continuous hu.2 hY (hRay u hu')
    refine mem_iUnion₂.2 ⟨y,hy,mem_iUnion₂.2 ⟨u,⟨hYu,hY⟩,?_⟩⟩
    rcases hzu with hz|⟨t,ht,rfl⟩
    · rw[mem_singleton_iff.1 hz,hL]
      exact Or.inl rfl
    · rw[hRay u hu' t ht]
      exact Or.inr ⟨t,ht,rfl⟩
  · intro z hz
    obtain ⟨y,hy,hzy⟩:=mem_iUnion₂.1 hz
    obtain ⟨u,hu,hzu⟩:=mem_iUnion₂.1 hzy
    have hu':∃y∈Y,‖u‖=1∧Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) b u) (𝓝[>]0) (𝓝 y):=
      ⟨y,hy,hu⟩
    obtain ⟨x,hx,hXu,hX⟩:=(hPhases u).2 hu'
    have hX':∃x∈X,‖u‖=1∧Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a u) (𝓝[>]0) (𝓝 x):=⟨x,hx,hXu,hX⟩
    have hL:=actual_full_ray_landing_image hd F F.continuous hX hu.2 (hRay u hX')
    rcases hzu with hz|⟨t,ht,rfl⟩
    · exact ⟨x,mem_iUnion₂.2 ⟨x,hx,mem_iUnion₂.2 ⟨u,⟨hXu,hX⟩,Or.inl rfl⟩⟩,
        hL.trans (mem_singleton_iff.1 hz).symm⟩
    · exact ⟨_,mem_iUnion₂.2 ⟨x,hx,mem_iUnion₂.2 ⟨u,⟨hXu,hX⟩,Or.inr ⟨t,ht,rfl⟩⟩⟩,hRay u hX' t ht⟩

theorem actual_high_region_image_from_true_rays {d:ℕ}(hd:2≤d){a b:ℂ}
    (ha:a∈multibrotSet d)(hb:b∈multibrotSet d)(F:ℂ≃ₜℂ)
    {R h:ℝ}(hR:0<R)(hRh:R≤h)
    (hRay:∀u:ℂ,‖u‖=1→∀t≥R,F (rayPt (fun p=>globalChi d hd p.1 p.2) a u t)=
      rayPt (fun p=>globalChi d hd p.1 p.2) b u t):
    F '' {z:ℂ|h≤greenPotential d a z}={z:ℂ|h≤greenPotential d b z}:=by
  have hPos(z:ℂ){c:ℂ}(hz:h≤greenPotential d c z):0<greenPotential d c z:=hR.trans_le (hRh.trans hz)
  apply subset_antisymm
  · rintro _ ⟨z,hz,rfl⟩
    obtain ⟨u,hu,he⟩:=exists_log_ray_of_green_pos hd (globalChart d hd) ha (hPos z hz)
    rw[logRay_real,Real.exp_log (hPos z hz)] at he
    rw[←he,hRay u hu _ (hRh.trans hz)]
    change h≤greenPotential d b (rayPt _ b u (greenPotential d a z))
    rw[ray_green hd (globalChart d hd) hb hu (hPos z hz)]
    exact hz
  · intro z hz
    obtain ⟨u,hu,he⟩:=exists_log_ray_of_green_pos hd (globalChart d hd) hb (hPos z hz)
    rw[logRay_real,Real.exp_log (hPos z hz)] at he
    refine ⟨rayPt (fun p=>globalChi d hd p.1 p.2) a u (greenPotential d b z),?_,?_⟩
    · change h≤greenPotential d a (rayPt _ a u (greenPotential d b z))
      rw[ray_green hd (globalChart d hd) ha hu (hPos z hz)]
      exact hz
    · exact (hRay u hu _ (hRh.trans hz)).trans he

end GeneralMultibrot.ActualNormalizedFilledEnd
