/- Exact same model phase labels up to a single (d−1)st-root rotation.
Use all genuine pulled root grids, with perfect actual cyclic order
and exact d^m landing-phase images. No assumed symbolic tuning or
reverse rational-lamination criterion. -/
module
public import GeneralMultibrot.ActualAKLSAllDepthPhaseFamily
public import GeneralMultibrot.ActualAKLSRelativeCircleOrder
public import GeneralMultibrot.ActualAKLSFineLatticeAngle
public import GeneralMultibrot.ActualFinitePrefixAbsoluteNonreturn

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory Bornology
open scoped Real
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualPairedSatelliteState
open GeneralMultibrot.ActualSatellitePortraitCard
open GeneralMultibrot.ActualLandingPhasePeriod
open GeneralMultibrot.ActualStrongPairedSatellite GeneralMultibrot.ActualSharedRelativeChartSelection
open GeneralMultibrot.ActualAKLSAllDepthPhaseFamily GeneralMultibrot.ActualAKLSFineLatticeAngle
open GeneralMultibrot.ActualAKLSRelativeCircleOrder GeneralMultibrot.ActualIntrinsicCompleteLiftPortrait
open GeneralMultibrot.ActualPuzzlePullbackRecurrence GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.LittleCycleDynamics
namespace GeneralMultibrot.ActualAKLSPhaseRotationRigidity
set_option maxHeartbeats 7000000

/-- Complete simultaneous exact all-depth phase identification, with
one single unit rotation whose (d−1)st power is one. -/
theorem actual_all_depth_model_phase_rotation {d n:ℕ}(hd:2≤d)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)
    {S:StrongPairedReturn d hd a b n}(C:SharedRelativeCharts S)(P:PhaseFamily C)
    (hJ:IsHomeomorph C.Ca.J)(hG:IsHomeomorph C.Cb.J)
    {α β:ℂ}(hα:α≠0)(hβ:β≠0)
    (hInf:Tendsto (fun z:ℂ=>C.Ca.J z/z) (cobounded ℂ) (𝓝 α))
    (hInG:Tendsto (fun z:ℂ=>C.Cb.J z/z) (cobounded ℂ) (𝓝 β)):
    ∃ζ:ℂ,‖ζ‖=1∧ζ^(d-1)=1∧
      ∀m w,w∈physicalFullPulledPhases S.base.left m C.x→P.Hb m w=ζ*P.Ha m w:=by
  let X:=fun m=>physicalFullPulledPhases S.base.left m C.x
  let Θ:=actualLandedPhases d hd a C.x
  obtain ⟨u₀,hu₀,v,hv,huv⟩:=C.hTwo
  let a₀:=C.Ha u₀
  let b₀:=C.Hb u₀
  have ha₀:‖a₀‖=1:=(C.hBijA.mapsTo hu₀).1
  have hb₀:‖b₀‖=1:=(C.hBijB.mapsTo (C.hΘ ▸ hu₀)).1
  have ha₀ne:a₀≠0:=norm_ne_zero_iff.1 (ha₀.trans_ne one_ne_zero)
  have hb₀ne:b₀≠0:=norm_ne_zero_iff.1 (hb₀.trans_ne one_ne_zero)
  let ζ:=b₀/a₀
  have hζ:‖ζ‖=1:=by rw [show ζ=b₀/a₀ from rfl,norm_div,hb₀,ha₀,div_one]
  have hBase(m:ℕ):u₀∈X m:=base_phase_mem_all_depths ha.1 C P hu₀ m
  have hBa(m:ℕ):P.Ha m u₀=a₀:=(phase_family_base_values ha.1 C P hu₀ m).1
  have hBb(m:ℕ):P.Hb m u₀=b₀:=(phase_family_base_values ha.1 C P hu₀ m).2
  have hLiftPow(m:ℕ)(w:ℂ)(hw:w∈X m):w^(d^(n*m))∈Θ:=by
    obtain ⟨u,hu,_,he,_⟩:=mem_iUnion₂.1 hw
    exact he.symm ▸ hu
  have hK:littleFill S.base.left.L⊆filledJuliaSet d a:=fun w hw=>littleCycle_subset_filled S.base.hn _
    (mem_littleCycle.2 ⟨0,S.base.hn,w,hw,rfl⟩)
  have hL:littleFill S.base.right.L⊆filledJuliaSet d b:=fun w hw=>littleCycle_subset_filled S.base.hn _
    (mem_littleCycle.2 ⟨0,S.base.hn,w,hw,rfl⟩)
  have hQ:0<C.q:=by have := C.hq;omega
  have huRep(k:ℕ):u₀^(d^(n*(C.q*k)))=u₀:=by
    induction k with
    | zero=>simp
    | succ k ih=>
      rw [Nat.mul_succ C.q k,Nat.mul_add,pow_add,pow_mul,ih,C.hPer u₀ hu₀]
  have hAll(m:ℕ)(w:ℂ)(hw:w∈X m):P.Hb m w=ζ*P.Ha m w:=by
    have hwa:‖P.Ha m w‖=1:=((P.HaBij m).mapsTo hw).1
    have hwb:‖P.Hb m w‖=1:=((P.HbBij m).mapsTo hw).1
    have hxaN:‖P.Ha m w/a₀‖=1:=by rw [norm_div,hwa,ha₀,div_one]
    have hxbN:‖P.Hb m w/b₀‖=1:=by rw [norm_div,hwb,hb₀,div_one]
    obtain ⟨x,hx,hxP⟩:=actual_angle_in_one_turn hxaN 0
    obtain ⟨y,hy,hyP⟩:=actual_angle_in_one_turn hxbN 0
    have hxy:x=y:=by
      apply actual_arbitrarily_fine_lattice_position_eq (by simpa using hx) (by simpa using hy)
      intro M
      let N:=C.q*(M+m+1)
      let D:=d^N
      have hmN:m≤N:=by dsimp [N];nlinarith
      have hMN:M≤N:=by dsimp [N];nlinarith
      have hD:0<D:=pow_pos (by omega:d>0) _
      have hNpow:∀k:ℕ,k≤d^k:=by
        intro k
        induction k with
        | zero=>simp
        | succ k ih=>
          rw [pow_succ]
          have h1:1≤d^k:=pow_pos (by omega:d>0) _
          have h2:2*(d^k)≤d*(d^k):=Nat.mul_le_mul_right _ hd
          rw [mul_comm d] at h2
          omega
      have hMD:M≤D:=hMN.trans (hNpow N)
      have hRep₀:u₀^(d^(n*N))=u₀:=huRep (M+m+1)
      have hRa:a₀^D=a₀:=by
        have h:=P.HaPow N u₀ (hBase N)
        rw [hBa N,hRep₀] at h
        exact h
      have hRb:b₀^D=b₀:=by
        have h:=P.HbPow N u₀ (hBase N)
        rw [hBb N,hRep₀] at h
        exact h
      have hwN:w∈X N:=P.Xmono hmN hw
      let I:=X N
      let i₀:I:=⟨u₀,hBase N⟩
      let i:I:=⟨w,hwN⟩
      obtain ⟨xa,xb,hxa,hxb,hxaP,hxbP,hOrd⟩:=
        actual_shared_relative_circle_order hd ha.1 hb.1 C.Ca.ha.1 C.Cb.ha.1 hK hL hJ hG
          C.Ca.Img C.Cb.Img hα hβ hInf hInG
          (fun j:I=>(j:ℂ)) (fun j:I=>P.Ha N j) (fun j:I=>P.Hb N j) i₀
          Subtype.val_injective (fun j=>(full_pulled_phases_membership ha.1 S.base.left N).1 j.2 |>.1)
          (fun j k he=>Subtype.ext ((P.HaBij N).injOn j.2 k.2 he))
          (fun j k he=>Subtype.ext ((P.HbBij N).injOn j.2 k.2 he))
          (fun j=>((P.HaBij N).mapsTo j.2).1) (fun j=>((P.HbBij N).mapsTo j.2).1)
          (fun j=>P.HaLim N j j.2) (fun j=>P.HbLim N j j.2)
      have hxEq:xa i=x:=actual_unique_angle_one_turn (a:=0) (by simpa only [zero_add] using hxa i) (by simpa using hx) (by
        rw [hxaP i,hxP,show P.Ha N (i₀:ℂ)=a₀ from hBa N,
          show P.Ha N (i:ℂ)=P.Ha m w from (P.HaCompat m N w hmN hw).symm])
      have hyEq:xb i=y:=actual_unique_angle_one_turn (a:=0) (by simpa only [zero_add] using hxb i) (by simpa using hy) (by
        rw [hxbP i,hyP,show P.Hb N (i₀:ℂ)=b₀ from hBb N,
          show P.Hb N (i:ℂ)=P.Hb m w from (P.HbCompat m N w hmN hw).symm])
      have hGrid(j:Fin D):∃l:I,P.Ha N l=a₀*phaseAngle ((j:ℝ)/(D:ℝ)):=by
        have he:(phaseAngle ((j:ℝ)/(D:ℝ)))^D=1:=
          (actual_unit_root_angle_lattice hD (show (j:ℝ)/(D:ℝ)∈Ico (0:ℝ) 1 from by
            have hDR:0<(D:ℝ):=by exact_mod_cast hD
            exact ⟨by positivity,(div_lt_one hDR).2 (by exact_mod_cast j.isLt)⟩)).2 ⟨j,rfl⟩
        have hRoot:a₀*phaseAngle ((j:ℝ)/(D:ℝ))∈pulledPhases d N
            (actualLandedPhases d hd C.Ca.a (C.Ca.J C.x)):=by
          refine ⟨by rw [norm_mul,ha₀,norm_phaseAngle,mul_one],?_⟩
          change (a₀*phaseAngle ((j:ℝ)/(D:ℝ)))^D∈_
          rw [mul_pow,hRa,he,mul_one]
          exact C.hBijA.mapsTo hu₀
        obtain ⟨z,hz,heq⟩:=(P.HaBij N).surjOn hRoot
        exact ⟨⟨z,hz⟩,heq⟩
      choose grid hGrid using hGrid
      have hGridA(j:Fin D):xa (grid j)=(j:ℝ)/(D:ℝ):=by
        refine actual_unique_angle_one_turn (a:=0) (by simpa only [zero_add] using hxa (grid j)) ?_ ?_
        · have hDR:0<(D:ℝ):=by exact_mod_cast hD
          exact ⟨by positivity,(by rw [zero_add];exact (div_lt_one hDR).2 (by exact_mod_cast j.isLt))⟩
        · rw [hxaP,hGrid,hBa N,mul_comm,mul_div_cancel_right₀ _ ha₀ne]
      have hGridBroot(j:Fin D):(phaseAngle (xb (grid j)))^D=1:=by
        have hPa:=P.HaPow N (grid j) (grid j).2
        have hPb:=P.HbPow N (grid j) (grid j).2
        have hAroot:(P.Ha N (grid j))^D=a₀:=by
          rw [hGrid,mul_pow,hRa]
          have hUnit:(phaseAngle ((j:ℝ)/(D:ℝ)))^D=1:=
            (actual_unit_root_angle_lattice hD (by
              have hDR:0<(D:ℝ):=by exact_mod_cast hD
              exact ⟨by positivity,(div_lt_one hDR).2 (by exact_mod_cast j.isLt)⟩)).2 ⟨j,rfl⟩
          rw [hUnit,mul_one]
        have he:C.Ha ((grid j:ℂ)^(d^(n*N)))=C.Ha u₀:=hPa.symm.trans hAroot
        have hew:=C.hBijA.injOn (hLiftPow N _ (grid j).2) hu₀ he
        rw [hew] at hPb
        rw [hxbP,hBb N,div_pow,hPb,hRb,div_self hb₀ne]
      have hGridB:∀j:Fin D,xb (grid j)=(j:ℝ)/(D:ℝ):=
        actual_ordered_lattice_labels_eq hD (by
          intro j k hjk
          apply (hOrd _ _).1
          rw [hGridA,hGridA]
          exact (div_lt_div_iff_of_pos_right (by exact_mod_cast hD)).2 (by exact_mod_cast hjk))
          (fun j=>(actual_unit_root_angle_lattice hD (hxb _)).1 (hGridBroot j))
      refine ⟨D,hMD,hD,?_⟩
      intro j
      simpa only [hxEq,hyEq,hGridA,hGridB] using hOrd i (grid j)
    have hPhase:P.Ha m w/a₀=P.Hb m w/b₀:=by rw [←hxP,←hyP,hxy]
    have hMul:=congrArg (fun z:ℂ=>z*b₀) hPhase
    rw [div_mul_cancel₀ _ hb₀ne] at hMul
    exact hMul.symm.trans (by dsimp [ζ];ring)
  have hu₁:u₀^(d^n)∈Θ:=by
    refine ⟨by simp [norm_pow,hu₀.1],?_⟩
    have h:=image_ray_lands hd (globalChart d hd) ha.1 hu₀.1 n hu₀.2
    rwa [show orbitPoint d a C.x n=C.x from C.hxP.periodic.2] at h
  let u₁:=u₀^(d^n)
  have hA₁:C.Ha u₁=a₀^d:=by
    have h:=P.HaPow 1 u₀ (hBase 1)
    rw [hBa 1,pow_one,mul_one] at h
    exact h.symm
  have hB₁:C.Hb u₁=b₀^d:=by
    have h:=P.HbPow 1 u₀ (hBase 1)
    rw [hBb 1,pow_one,mul_one] at h
    exact h.symm
  have hEq:=hAll 0 u₁ (base_phase_mem_all_depths ha.1 C P hu₁ 0)
  rw [(phase_family_base_values ha.1 C P hu₁ 0).1,(phase_family_base_values ha.1 C P hu₁ 0).2,hA₁,hB₁] at hEq
  have hζA:ζ*a₀=b₀:=div_mul_cancel₀ _ ha₀ne
  have hPow:ζ^d=ζ:=by
    rw [←hζA,mul_pow] at hEq
    exact mul_right_cancel₀ (pow_ne_zero _ ha₀ne) hEq
  have hζne:ζ≠0:=norm_ne_zero_iff.1 (hζ.trans_ne one_ne_zero)
  have hFinal:ζ^(d-1)=1:=by
    rw [show d=d-1+1 by omega,pow_succ] at hPow
    exact mul_right_cancel₀ hζne (hPow.trans (one_mul ζ).symm)
  exact ⟨ζ,hζ,hFinal,hAll⟩

end GeneralMultibrot.ActualAKLSPhaseRotationRigidity
