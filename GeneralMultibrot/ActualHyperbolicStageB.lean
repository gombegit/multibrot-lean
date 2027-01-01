/- Actual general-degree hyperbolic-center passage, using physical
center cycle marks and actual normalized Riemann charts and ray
coordinates along a complex radial multiplier parameter. -/
module
public import GeneralMultibrot.ActualMotionBasinStageB
public import GeneralMultibrot.CenterPhaseJordan
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.Slod GeneralMultibrot.FatouComponentCover
open GeneralMultibrot.CenterBasinChart GeneralMultibrot.CenterPhaseJordan
open GeneralMultibrot.ActualLogRayDepth
namespace GeneralMultibrot.ActualMotionQuasisymmetry
set_option maxHeartbeats 2000000

def rotateMotion (M:Motion)(ξ:ℂ)(hξ:‖ξ‖=1):Motion where
  H:=fun t=>M.H (t*ξ)
  start:=fun z=>by rw [zero_mul,M.start]
  hol:=fun z=>(M.hol z).comp (by fun_prop) (fun t ht=>by
    rw [mem_ball_zero_iff,norm_mul,hξ,mul_one];exact mem_ball_zero_iff.1 ht)
  cont:=by
    let F:=fun p:ℂ × ℂ=>(p.1*ξ,p.2)
    have hF:Continuous F:=by dsimp [F];fun_prop
    have hFM:MapsTo F (ball 0 1 ×ˢ univ) (ball 0 1 ×ˢ univ):=by
      intro p hp;refine ⟨?_,mem_univ _⟩
      change p.1*ξ∈ball (0:ℂ) 1
      rw [mem_ball_zero_iff,norm_mul,hξ,mul_one];exact mem_ball_zero_iff.1 hp.1
    exact M.cont.comp hF.continuousOn hFM
  cont_symm:=by
    let F:=fun p:ℂ × ℂ=>(p.1*ξ,p.2)
    have hF:Continuous F:=by dsimp [F];fun_prop
    have hFM:MapsTo F (ball 0 1 ×ˢ univ) (ball 0 1 ×ˢ univ):=by
      intro p hp;refine ⟨?_,mem_univ _⟩
      change p.1*ξ∈ball (0:ℂ) 1
      rw [mem_ball_zero_iff,norm_mul,hξ,mul_one];exact mem_ball_zero_iff.1 hp.1
    exact M.cont_symm.comp hF.continuousOn hFM

def cycleMarkSet (d:ℕ)(c z:ℂ)(n:ℕ):Set ℂ:=range fun i:Fin n=>orbitPoint d c z i

lemma cycleMarkSet_finite (d:ℕ)(c z:ℂ)(n:ℕ):(cycleMarkSet d c z n).Finite:=finite_range _

lemma center_mark_closure_unique {d n:ℕ}(hd:2≤d){c:ℂ}(hc:IsCenter d c n)
    {x:ℂ}(hx:x∈cycleMarkSet d c 0 n)(hcl:x∈closure (fatouComponent d c 0)):x=0:=by
  obtain ⟨i,rfl⟩:=hx
  have hn:=hc.1
  have hPer:(criticalIter d c)^[n] 0=0:=hc.periodic.2
  by_cases hi:(i:ℕ)=0
  · simp [hi,orbitPoint]
  let z:=orbitPoint d c 0 i
  have hz:z∈interior (filledJuliaSet d c):=center_orbit_interior hd hn hPer i
  have hw:z∈fatouComponent d c z:=mem_connectedComponentIn hz
  have hOp:=fatouComponent_isOpen d c z
  obtain ⟨q,hq,hq'⟩:=mem_closure_iff_nhds.1 hcl (fatouComponent d c z) (hOp.mem_nhds hw)
  have he:fatouComponent d c 0=fatouComponent d c z:=
    (connectedComponentIn_eq hq').trans (connectedComponentIn_eq hq).symm
  have hne:=center_actual_phase_distinct hd hc (i:=0) (j:=i) hn i.isLt (Ne.symm hi)
  exact False.elim (hne he)

lemma center_closed_chart_only_mark {d n:ℕ}(hd:2≤d){c:ℂ}(hc:IsCenter d c n)
    (B:ClosedBasinDisc (fatouComponent d c 0) 0):
    B.Ψ 0∈cycleMarkSet d c 0 n ∧
    ∀ b∈closedBall (0:ℂ) 1,b≠0→B.Ψ b∉cycleMarkSet d c 0 n:=by
  have h0:=closedDisc_zero B
  refine ⟨?_,?_⟩
  · rw [h0]
    exact ⟨⟨0,hc.1⟩,by simp [orbitPoint]⟩
  · intro b hb hb0 he
    have hh:=center_mark_closure_unique hd hc he (B.bij.mapsTo hb)
    exact hb0 (B.bij.injOn hb (mem_closedBall_self one_pos.le) (hh.trans h0.symm))

lemma center_cycleMarkSet_motion {d n:ℕ}{c c':ℂ}{z:ℂ}(H:ℂ≃ₜℂ)
    (h:∀ i<n,H (orbitPoint d c 0 i)=orbitPoint d c' z i):
    H '' cycleMarkSet d c 0 n=cycleMarkSet d c' z n:=by
  rw [cycleMarkSet,cycleMarkSet,←range_comp]
  congr 1
  funext i
  exact h i i.isLt

/-- Construct the actual chart-reset radial family. At zero the initial
ray frame is literally the given one; at every positive parameter the
ray is the actual moved ray, and the internal radius is the new true
normalized one. -/
theorem actual_radial_basin_family_exists (M:Motion){r:ℝ}(hr:0≤r)(hr1:r<1)
    (F:BasinRayFrame)
    (hD:∀ a∈Icc (0:ℝ) r,Nonempty (ClosedBasinDisc (M.H a '' F.U) (M.H a F.z))) :
    ∃ G:ℝ→BasinRayFrame,G 0=F∧
      ∀ a∈Icc (0:ℝ) r,BasinFrameMove F (G a) (M.H a):=by
  classical
  let G:ℝ→BasinRayFrame:=fun a=>
    if h:a∈Icc (0:ℝ) r∧a≠0 then
      movedBasinFrame F (M.H a) (Classical.choice (hD a h.1))
        ((M.H a).isOpenMap _ F.openU) rfl rfl
    else F
  have hG0:G 0=F:=by simp [G]
  refine ⟨G,hG0,?_⟩
  intro a ha
  by_cases ha0:a=0
  · subst a
    rw [hG0]
    have hM:M.H 0=Homeomorph.refl ℂ:=by ext x;exact M.start x
    rw [Complex.ofReal_zero,hM];refine ⟨by simp, rfl,by simp,rfl,rfl,fun _=>rfl⟩
  · rw [show G a=movedBasinFrame F (M.H a) (Classical.choice (hD a ha))
        ((M.H a).isOpenMap _ F.openU) rfl rfl by dsimp only [G];rw [dif_pos ⟨ha,ha0⟩]]
    exact movedBasinFrame_move _ _ _ _

/-- Stage B of the physical center passage for all degrees.
The initial external ray is supplied by its actual positive-height
coordinates; every moved ray point is then the corresponding actual
positive-height point, including the complete landing path by continuity. -/
theorem actual_hyperbolic_stage_B :
    ∃ C:ℝ,2≤C∧∃ e:ℕ,∀ {d n:ℕ}(hd:2≤d){c:ℂ}
      (A:HyperbolicMultiplierChart d n c),
      ∃ Z:ℂ→ℂ,∃ M:Motion,∃ B:ClosedBasinDisc (fatouComponent d A.center 0) 0,
      ∀ (u:ℂ)(hu:‖u‖=1)(y:ℂ)(R:Path (B.Ψ u) y)
        (ζ:unitInterval→ℂ),
        (∀ t:unitInterval,0<t→0<(ζ t).re∧R t=logRay d hd A.center (ζ t))→
        (∀ t,R t∉cycleMarkSet d A.center 0 n)→
        ∀ (ξ:ℂ),‖ξ‖=1→∀ r:ℝ,0≤r → r<1 →∀ ℓ:ℝ,0≤ℓ→
        Short (cycleMarkSet d A.center 0 n)ᶜ (ed (cycleMarkSet d A.center 0 n))
          ((B.jordan.rad (q:=1/2) (by norm_num) (by norm_num) hu).trans R) ℓ→
      ∃ G:BasinRayFrame,
        G.z=Z ((r:ℂ)*ξ)∧G.U=fatouComponent d (A.ψ ((r:ℂ)*ξ)) (Z ((r:ℂ)*ξ))∧
        G.E=cycleMarkSet d (A.ψ ((r:ℂ)*ξ)) (Z ((r:ℂ)*ξ)) n∧
        (∀ t:unitInterval,0<t→G.R t=logRay d hd (A.ψ ((r:ℂ)*ξ)) (ζ t))∧
        Short G.Eᶜ (ed G.E) G.path (C*(1/(1-r))^e*(1+ℓ)):=by
  obtain ⟨C,hC,e,hPoly⟩:=actual_basin_radial_frame_polynomial
  refine ⟨C,hC,e,?_⟩
  intro d n hd c A
  obtain ⟨Z,M,B,hZ,hMark,hRay,hD⟩:=actual_hyperbolic_closed_basin_motion_with_marks hd A
  refine ⟨Z,M,B,?_⟩
  intro u hu y R ζ hR hAvoid ξ hξ r hr hr1 ℓ hℓ hShort
  have hUb:Bornology.IsBounded (fatouComponent d A.center 0):=
    (isCompact_filledJuliaSet hd _).isBounded.subset ((connectedComponentIn_subset _ _).trans interior_subset)
  have hUn:(fatouComponent d A.center 0)ᶜ.Nonempty:=by
    by_contra! h
    have he:fatouComponent d A.center 0=univ:=by simpa using h
    exact NormedSpace.unbounded_univ ℝ ℂ (he ▸ hUb)
  obtain ⟨hME,hOnly⟩:=center_closed_chart_only_mark hd A.center_exact B
  let F:BasinRayFrame:=⟨fatouComponent d A.center 0,0,B,fatouComponent_isOpen _ _ _,
    hUn,cycleMarkSet d A.center 0 n,cycleMarkSet_finite _ _ _ _,hME,hOnly,u,hu,y,R,hAvoid⟩
  let N:=rotateMotion M ξ hξ
  have hMu(a:ℝ)(ha:a∈Icc (0:ℝ) r):((a:ℂ)*ξ)∈ball (0:ℂ) 1:=by
    rw [mem_ball_zero_iff,norm_mul,hξ,mul_one,Complex.norm_real,Real.norm_of_nonneg ha.1]
    exact ha.2.trans_lt hr1
  have hD' : ∀ a∈Icc (0:ℝ) r,Nonempty (ClosedBasinDisc (N.H a '' F.U) (N.H a F.z)):=by
    intro a ha
    obtain ⟨hF,hNon⟩:=hD _ (hMu a ha)
    change Nonempty (ClosedBasinDisc (M.H ((a:ℂ)*ξ) '' fatouComponent d A.center 0) (M.H ((a:ℂ)*ξ) 0))
    rw [hF,hZ _ (hMu a ha)]
    exact hNon
  obtain ⟨G,hG0,hG⟩:=actual_radial_basin_family_exists N hr hr1 F hD'
  have hFinal:=hPoly N r hr hr1 F G hG0 hG ℓ hℓ hShort
  have hStep:=hG r ⟨hr,le_rfl⟩
  have hGz:(G r).z=Z ((r:ℂ)*ξ):=by
    rw [←closedDisc_zero (G r).D,←hStep.mark,closedDisc_zero]
    exact hZ _ (hMu r ⟨hr,le_rfl⟩)
  refine ⟨G r,hGz,?_,?_,?_,hFinal⟩
  · rw [←hStep.domain]
    exact (hD _ (hMu r ⟨hr,le_rfl⟩)).1
  · rw [←hStep.marks]
    exact center_cycleMarkSet_motion _ (hMark _ (hMu r ⟨hr,le_rfl⟩))
  · intro t ht
    rw [hStep.ray,(hR t ht).2]
    exact hRay _ (hMu r ⟨hr,le_rfl⟩) _ (hR t ht).1

end GeneralMultibrot.ActualMotionQuasisymmetry
