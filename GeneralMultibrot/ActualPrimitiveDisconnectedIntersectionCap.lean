/- A disconnected intersection yields a genuine open round cap in
the bounded full ambient carrier. The exterior coordinate is
punctured-disk, holomorphic and univalent. No radial landing or
local connectivity of any continuum is used. -/
module
public import GeneralMultibrot.ActualPrimitiveHoleTangentBall
public import GeneralMultibrot.ActualPrimitivePuncturedDiskShortCrosscut
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.Crosscut.Inside
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.Crosscut.Endpoints
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open TauCeti
open GeneralMultibrot.LittleCycleFullness
open GeneralMultibrot.ActualPrimitiveDisconnectedIntersectionHole
open GeneralMultibrot.ActualPrimitiveHoleTangentBall
open GeneralMultibrot.ActualPrimitivePuncturedDiskShortCrosscut
namespace GeneralMultibrot.ActualPrimitiveDisconnectedIntersectionCap
set_option maxHeartbeats 3000000
abbrev Disk : Set ℂ:=ball 0 1 \ {0}

theorem actual_disconnected_intersection_round_cap {K L C:Set ℂ}
    (hK:IsCompact K)(hL:IsCompact L)(hKc:IsPreconnected K)(hLc:IsPreconnected L)
    (hLf:IsPreconnected Lᶜ)(hCb:IsBounded C)(hCf:IsPreconnected Cᶜ)
    (hKC:K⊆C)(hLC:L⊆C)(hBad:¬IsPreconnected (K∩L))
    {f ψ:ℂ→ℂ}(hf:DifferentiableOn ℂ f Disk)(hi:InjOn f Disk)
    (hExt:f ''Disk=Kᶜ)(hψ:ContinuousOn ψ Kᶜ)
    (hInv:∀z∈Kᶜ,ψ z∈Disk∧f (ψ z)=z)
    (hBound:IsBounded (f ''Ann))
    {δ:ℝ}(hδ:0<δ)(hAway:∀w∈Disk,f w∈C→δ≤‖w‖) :
    ∃ζ:ℂ,∃ρ:ℝ,‖ζ‖=1∧0<ρ∧ρ<1/2∧
      f ''(Disk∩ball ζ ρ)⊆C:=by
  obtain ⟨a,W,hW,hWo,hWc,hWne,hWb,hWout,hWC,hWfront,x,hx,hxK,hxL⟩:=
    actual_disconnected_intersection_hole hK hL hKc hLc hLf hCb hCf hKC hLC hBad
  obtain ⟨z,q,r,ε,hr,hε,hqK,hqCl,hBW,hSep⟩:=actual_hole_tangent_ball hK hL hW hx hxK hxL
  let B:=ball z r
  let S:=ψ ''B
  have hBK:B⊆Kᶜ:=fun u hu huK=>hWout (hBW hu) (Or.inl huK)
  have hBC:B⊆C:=hBW.trans hWC
  have hSD:S⊆Disk:=by rintro _ ⟨u,hu,rfl⟩;exact (hInv u (hBK hu)).1
  have hSImg:f ''S=B:=by
    rw [image_image]
    ext u
    constructor
    · rintro ⟨v,hv,rfl⟩
      change f (ψ v)∈B
      rwa [(hInv _ (hBK hv)).2]
    · intro hu
      exact ⟨u,hu,(hInv _ (hBK hu)).2⟩
  have hSc:IsPreconnected S:=(convex_ball _ _).isPreconnected.image ψ (hψ.mono hBK)
  have hSCl:closure S⊆closedBall (0:ℂ) 1:=closure_minimal
    (fun w hw=>closedBall_subset_closedBall le_rfl (ball_subset_closedBall ((hSD hw).1))) isClosed_closedBall
  have hSClCompact:IsCompact (closure S):=(isCompact_closedBall _ _).of_isClosed_subset isClosed_closure hSCl
  have hSδ:closure S⊆{w:ℂ|δ≤‖w‖}:=closure_minimal
    (fun w hw=>hAway w (hSD hw) (hBC (hSImg ▸ mem_image_of_mem f hw)))
    (isClosed_le continuous_const continuous_norm)
  have hBadCl:¬closure S⊆Disk:=by
    intro hc
    have hImageClosed:IsClosed (f ''closure S):=
      (hSClCompact.image_of_continuousOn (hf.continuousOn.mono hc)).isClosed
    have hq:f ''closure S⊆Kᶜ:=by rw [←hExt];exact image_mono hc
    have hBcl:closure B⊆f ''closure S:=closure_minimal
      (hSImg ▸ image_mono subset_closure) hImageClosed
    exact hq (hBcl hqCl) hqK
  obtain ⟨ζ,hζCl,hζOut⟩:=not_subset.mp hBadCl
  have hζ0:ζ≠0:=by intro h;have h' : δ ≤ ‖ζ‖ :=hSδ hζCl;rw [h,norm_zero] at h';linarith
  have hζ:‖ζ‖=1:=le_antisymm (mem_closedBall_zero_iff.1 (hSCl hζCl))
    (le_of_not_gt fun h=>hζOut ⟨mem_ball_zero_iff.2 h,hζ0⟩)
  let w:=ψ z
  have hzB:z∈B:=mem_ball_self hr
  have hwS:w∈S:=mem_image_of_mem ψ hzB
  have hwζ:w≠ζ:=by
    intro h
    have hn:=mem_ball_zero_iff.1 (hSD hwS).1
    rw [h,hζ] at hn
    exact (lt_irrefl _ hn)
  have hdist:0<dist w ζ:=dist_pos.mpr hwζ
  have hAD:Ann⊆Disk:=by
    intro u hu
    refine ⟨hu.1,?_⟩
    intro he
    exact hu.2 (he ▸ mem_closedBall_self (by norm_num:(0:ℝ)≤1/2))
  obtain ⟨ρ,hρ,hρhalf,hSmall⟩:=actual_punctured_disk_crosscut_small
    (hf.mono hAD) (hi.mono hAD) hBound hζ (half_pos hε) hdist
  obtain ⟨v,hvBall,hvS⟩:=mem_closure_iff_nhds.1 hζCl _ (ball_mem_nhds ζ hρ.1)
  obtain ⟨s,hsS,hsDist⟩:=hSc.intermediate_value hvS hwS
    (f:=fun u:ℂ=>dist u ζ) (by fun_prop) ⟨(mem_ball.1 hvBall).le,hρ.2.le⟩
  let A:=ball (0:ℂ) 1∩sphere ζ ρ
  have hsA:s∈A:=⟨(hSD hsS).1,mem_sphere.2 hsDist⟩
  have hAA:A⊆Ann:=actual_crosscut_subset_ann hζ hρhalf
  have hADisk:A⊆Disk:=hAA.trans hAD
  have hsB:f s∈B:=hSImg ▸ mem_image_of_mem f hsS
  have hAout:f ''A⊆(K∪L)ᶜ:=by
    rintro _ ⟨u,hu,rfl⟩
    intro he
    rcases he with hk|hl
    · have he':f u∈Kᶜ:=hExt ▸ mem_image_of_mem f (hADisk hu)
      exact he' hk
    · exact hSep _ hsB (mem_ball.2 ((hSmall u hu s hsA).trans (half_lt_self hε))) hl
  have hAc:IsPreconnected (f ''A):=
    (isPathConnected_ball_inter_sphere (ζ := ζ) (c := 0) (by simpa [dist_zero_right] using hζ) hρ.1
      (by linarith : ρ<2*(1:ℝ))).isConnected.isPreconnected.image f
        (hf.continuousOn.mono hADisk)
  have hfsW:f s∈connectedComponentIn (K∪L)ᶜ a:=hW ▸ hBW hsB
  have hAW:f ''A⊆W:=by
    have h:=hAc.subset_connectedComponentIn (mem_image_of_mem f hsA) hAout
    rwa [←connectedComponentIn_eq hfsW,←hW] at h
  have hCapAnn:Disk∩ball ζ ρ⊆Ann:=by
    intro u hu
    refine ⟨hu.1.1,?_⟩
    have hh:‖ζ‖≤dist u ζ+‖u‖:=by
      calc
        ‖ζ‖=‖(ζ-u)+u‖:=by congr 1 <;> ring
        _≤‖ζ-u‖+‖u‖:=norm_add_le _ _
        _=dist u ζ+‖u‖:=by rw [dist_comm,dist_eq_norm]
    rw [hζ] at hh
    have hh':dist u ζ<ρ:=mem_ball.1 hu.2
    rw [mem_closedBall_zero_iff]
    linarith
  have hCapB:IsBounded (f ''(Disk∩ball ζ ρ)):=hBound.subset (image_mono hCapAnn)
  have hDopen:IsOpen Disk:=isOpen_ball.sdiff isClosed_singleton
  have hFront:frontier (f ''Disk)∩frontier (f ''(Disk∩ball ζ ρ))⊆K:=by
    intro u hu
    rw [hExt,frontier_compl] at hu
    exact hK.isClosed.closure_subset hu.1.1
  have hHull:=image_inter_ball_subset_filledHull_of_frontier_subset hDopen hf hi hCapB hFront
  have hRing: f ''(Disk∩sphere ζ ρ)⊆C:=
    (image_mono (fun w (hw : w ∈ Disk ∩ sphere ζ ρ) =>show w∈A from ⟨hw.1.1,hw.2⟩)).trans (hAW.trans hWC)
  have hsub:=TauCeti.filledHull_mono (union_subset hRing hKC)
  rw [TauCeti.filledHull_eq_self hCf (unbounded_compl_of_bounded hCb)] at hsub
  exact ⟨ζ,ρ,hζ,hρ.1,hρhalf,hHull.trans hsub⟩
end GeneralMultibrot.ActualPrimitiveDisconnectedIntersectionCap
