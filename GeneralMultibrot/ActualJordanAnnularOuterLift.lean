/-
Private general-degree Multibrot. True outer annular collar of a
Jordan old host with arbitrary full compact inner flower. The actual
Caratheodory disk chart centered in the flower gives an outer collar;
its oriented strip lift approaches the upper ideal line uniformly.
No local connectivity of the inner compact flower is used.
-/
module
public import GeneralMultibrot.CanonicalActualAnnularChart
public import GeneralMultibrot.ActualAnnularAnalyticLift
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.Jordan.Approach
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.BoundaryCorrespondence
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected

@[expose] public section
open Set Filter Topology Metric Complex Function Bornology
open scoped Real
open GeneralMultibrot.BoundedCoverWidth GeneralMultibrot.BoundedLocalBranches
open GeneralMultibrot.AnnularCollarCover GeneralMultibrot.AnnularTurnLift GeneralMultibrot.AnnularMarking
open GeneralMultibrot.ActualAnnularAnalyticLift
noncomputable section
namespace GeneralMultibrot.ActualJordanAnnularOuterLift
set_option maxHeartbeats 1800000

/-- Compact subsets of the physical domain are bounded strictly
inside the actual Riemann disk under its inverse. -/
theorem disk_compact_preimage_radius {g:ℂ→ℂ} {U K:Set ℂ}
    (hd:DifferentiableOn ℂ g (ball 0 1)) (hg:BijOn g (ball 0 1) U)
    (hK:IsCompact K) (hKU:K⊆U) (hKn:K.Nonempty):
    ∃r:ℝ,0<r∧r<1∧∀z∈ball (0:ℂ) 1,g z∈K→‖z‖<r := by
  let V:={z:ℂ|z∈ball 0 1∧g z∈K}
  have hVc:IsCompact V:=TauCeti.isCompact_inter_preimage_of_differentiableOn_of_injOn
    isOpen_ball hd hg.injOn hK (by rw [hg.image_eq];exact hKU)
  obtain ⟨w,hw⟩:=hKn
  obtain ⟨z,hz,he⟩:=hg.surjOn (hKU hw)
  have hzV:z∈V:=⟨hz,he.symm ▸ hw⟩
  obtain ⟨a,ha,hMax⟩:=hVc.exists_isMaxOn ⟨z,hzV⟩ continuous_norm.continuousOn
  have ha1:‖a‖<1:=mem_ball_zero_iff.1 ha.1
  let r:ℝ:=(‖a‖+1)/2
  refine ⟨r,by dsimp [r];positivity,by dsimp [r];linarith,?_⟩
  intro z hz hw
  have hle:‖z‖≤‖a‖:=hMax (show z∈V from ⟨hz,hw⟩)
  dsimp [r]
  linarith

/-- Genuine Jordan outer collar and its annular lift. The angular
orientation is fixed by winding around a point of the inner hole. -/
structure JordanOuterLift (U K:Set ℂ) (R:ℂ→ℂ) (h:ℝ) where
  g:ℂ→ℂ
  gcont:ContinuousOn g (closedBall (0:ℂ) 1)
  gdiff:DifferentiableOn ℂ g (ball (0:ℂ) 1)
  gbij:BijOn g (ball (0:ℂ) 1) U
  e:closedBall (0:ℂ) 1 ≃ₜ closure U
  eEq:∀z:closedBall (0:ℂ) 1,(e z:ℂ)=g z
  center:g 0∈K
  a:ℝ
  m:ℝ
  aPos:0<a
  mPos:0<m
  aNorm:a*Real.exp (2*Real.pi*m)=1
  T:ℂ→ℂ
  Tdiff:DifferentiableOn ℂ T (verticalStrip m)
  Tinj:InjOn T (verticalStrip m)
  Tmap:MapsTo T (verticalStrip m) (verticalStrip h)
  Tphysical:∀z∈verticalStrip m,R (T z)=g ((a:ℂ)*annularExp z)
  Tperiod:∀z∈verticalStrip m,∀n:ℤ,T (z+(n:ℂ)*I)=T z+(n:ℂ)*I
  Tupper:∀ε>0,∃δ>0,∀z∈verticalStrip m,m-δ<z.re→h-ε<(T z).re

/-- Unconditional upper Jordan marking lift for the actual annulus
chart. The compact preimage argument proves the required upper
uniformity without a boundary map of the annulus itself. -/
theorem actual_jordan_outer_lift {U K:Set ℂ} (hJ:TauCeti.IsJordanDomain U)
    (hK:IsCompact K) (hKn:K.Nonempty) (hKU:K⊆U) {R:ℂ→ℂ} {h:ℝ}
    (A:AnnularStripCover h (U\K) R)
    (hRs:∀y∈U\K,∃z∈verticalStrip h,R z=y)
    (hRf:∀z∈verticalStrip h,∀w∈verticalStrip h,R z=R w→∃n:ℤ,w=z+(n:ℂ)*I)
    (hRw:∀a∈K,∀z∈verticalStrip h,∃L,WindingWitness (fun t:ℝ=>R (z+(t:ℂ)*I)) a 1 L)
    (hLow:∀O∈𝓝ˢ K,∃ε>0,∀z∈verticalStrip h,z.re<ε→R z∈O) :
    Nonempty (JordanOuterLift U K R h) := by
  classical
  obtain ⟨a0,ha0⟩:=hKn
  obtain ⟨g,hgc,hgd,hgb,hg0,e,he⟩:=TauCeti.exists_homeomorph_closedBall_closure_of_isJordanCurve_frontier_of_mem
    hJ.isOpen hJ.isConnected hJ.isBounded hJ.isJordanCurve_frontier (hKU ha0)
  obtain ⟨r,hr,hr1,hRad⟩:=disk_compact_preimage_radius hgd hgb hK hKU ⟨a0,ha0⟩
  let a:ℝ:=(r+1)/2
  have ha:0<a:=by dsimp [a];positivity
  have ha1:a<1:=by dsimp [a];linarith
  have hra:r<a:=by dsimp [a];linarith
  let m:ℝ:=-(Real.log a)/(2*Real.pi)
  have hm:0<m:=div_pos (neg_pos.mpr (Real.log_neg ha ha1)) (by positivity)
  have haE:a*Real.exp (2*Real.pi*m)=1:=by
    have hEq:2*Real.pi*m= -Real.log a:=by dsimp [m];field_simp
    rw [hEq,Real.exp_neg,Real.exp_log ha,mul_inv_cancel₀ ha.ne']
  let E:ℂ→ℂ:=fun z=>g ((a:ℂ)*annularExp z)
  let g':ℂ→ℂ:=fun z=>g ((a:ℂ)*z)
  have hNorm(z:ℂ)(hz: z∈verticalStrip m):r<‖(a:ℂ)*annularExp z‖∧‖(a:ℂ)*annularExp z‖<1:=by
    have hh:=annularExp_maps hz
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha]
    exact ⟨hra.trans (by simpa only [mul_one] using mul_lt_mul_of_pos_left hh.1 ha),
      by rw [←haE];exact mul_lt_mul_of_pos_left hh.2 ha⟩
  have hEarg(z:ℂ)(hz:z∈verticalStrip m):(a:ℂ)*annularExp z∈ball (0:ℂ) 1:=
    mem_ball_zero_iff.2 (hNorm z hz).2
  have hEd:DifferentiableOn ℂ E (verticalStrip m):=
    hgd.comp ((show DifferentiableOn ℂ (fun _ : ℂ=>(a:ℂ)) (verticalStrip m) from differentiableOn_const (a:ℂ)).mul (fun z _=>(annularExp_deriv z).differentiableAt.differentiableWithinAt)) hEarg
  have hEm:MapsTo E (verticalStrip m) (U\K):=by
    intro z hz
    refine ⟨hgb.mapsTo (hEarg z hz),?_⟩
    intro h
    exact not_lt_of_gt (hNorm z hz).1 (hRad _ (hEarg z hz) h)
  have hEp:∀z∈verticalStrip m,E (z+I)=E z:=fun z _=>by dsimp [E];rw [annularExp_period]
  have hEf:∀z∈verticalStrip m,∀w∈verticalStrip m,E z=E w→∃n:ℤ,w=z+(n:ℂ)*I:=by
    intro z hz w hw hzW
    have heq:(a:ℂ)*annularExp z=(a:ℂ)*annularExp w:=hgb.injOn (hEarg z hz) (hEarg w hw) hzW
    exact annularExp_eq_imp_deck (mul_left_cancel₀ (ofReal_ne_zero.2 ha.ne') heq)
  let M:=Real.exp (2*Real.pi*m)
  have hMd:∀z∈ball (0:ℂ) M,(a:ℂ)*z∈ball (0:ℂ) 1:=by
    intro z hz
    apply mem_ball_zero_iff.2
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha,←haE]
    exact mul_lt_mul_of_pos_left (mem_ball_zero_iff.1 hz) ha
  have hgd':DifferentiableOn ℂ g' (ball (0:ℂ) M):=hgd.comp (by fun_prop) hMd
  have hgi':InjOn g' (ball (0:ℂ) M):=fun z hz w hw e=>mul_left_cancel₀ (ofReal_ne_zero.2 ha.ne') (hgb.injOn (hMd z hz) (hMd w hw) e)
  let s:ℂ:=((m/2:ℝ):ℂ)
  have hs:s∈verticalStrip m:=by change 0<m/2∧m/2<m;constructor <;> linarith
  obtain ⟨L,hEW⟩:=analytic_disk_winding (m:=g') (r:=M) (s:=s) (Real.exp_pos _) hgd' hgi' hs le_rfl
  have hEW':WindingWitness (fun t:ℝ=>E (s+(t:ℂ)*I)) a0 1 L:=by
    change WindingWitness (fun t:ℝ=>g' (annularExp (s+(t:ℂ)*I))) a0 1 L
    have e0:g' 0=a0:=by simpa [g'] using hg0
    rw [←e0];exact hEW
  obtain ⟨T,hTd,hTi,hTm,hTE,hTp⟩:=actual_marked_annular_lift A hRs hRf
    (q:=a0) (fun z hz e=>(A.maps hz).2 (e.symm ▸ ha0)) (hRw a0 ha0) hEd hEm hEp hEf hs hEW'
  let K0:=g '' closedBall (0:ℂ) a
  have hK0c:IsCompact K0:=(isCompact_closedBall _ _).image_of_continuousOn (hgc.mono (closedBall_subset_closedBall ha1.le))
  have hK0U:K0⊆U:=by
    rintro _ ⟨z,hz,rfl⟩
    exact hgb.mapsTo (closedBall_subset_ball ha1 hz)
  have hK0ne:K0.Nonempty:=(nonempty_closedBall.2 ha.le).image _
  let O:=g '' ball (0:ℂ) a
  have hOo:IsOpen O:=TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball
    (hgd.mono (ball_subset_ball ha1.le)) (hgb.injOn.mono (ball_subset_ball ha1.le))
  have hKO:K⊆O:=by
    intro w hw
    obtain ⟨z,hz,heq⟩:=hgb.surjOn (hKU hw)
    exact ⟨z,mem_ball_zero_iff.2 ((hRad _ hz (heq.symm ▸ hw)).trans hra),heq⟩
  obtain ⟨η,hη,hLowη⟩:=hLow O (hOo.mem_nhdsSet.mpr hKO)
  have hUpper:∀ε>0,∃δ>0,∀z∈verticalStrip m,m-δ<z.re→h-ε<(T z).re:=by
    intro ε hε
    let C: Set ℂ := Icc (min η (h/2)) (h-ε) ×ℂ Icc 0 1
    have hCc:IsCompact C:=isCompact_Icc.reProdIm isCompact_Icc
    have hCS:C⊆verticalStrip h:=by
      intro z hz
      exact ⟨(lt_min hη (half_pos A.pos)).trans_le (mem_reProdIm.mp hz).1.1,
        (mem_reProdIm.mp hz).1.2.trans_lt (sub_lt_self _ hε)⟩
    let J:=K0∪R '' C
    have hJc:IsCompact J:=hK0c.union (hCc.image_of_continuousOn (A.holo.continuousOn.mono hCS))
    have hJU:J⊆U:=union_subset hK0U (fun w hw=>by obtain ⟨z,hz,rfl⟩:=hw;exact (A.maps (hCS hz)).1)
    obtain ⟨ρ,hρ,hρ1,hρR⟩:=disk_compact_preimage_radius hgd hgb hJc hJU (hK0ne.mono subset_union_left)
    have hLim : Tendsto (fun t:ℝ=>a*Real.exp (2*Real.pi*t)) (𝓝 m) (𝓝 1):=by
      have hC:Continuous (fun t:ℝ=>a*Real.exp (2*Real.pi*t)):=by fun_prop
      have ht:Tendsto (fun t:ℝ=>a*Real.exp (2*Real.pi*t)) (𝓝 m) (𝓝 (a*Real.exp (2*Real.pi*m))):=hC.continuousAt.tendsto
      rwa [haE] at ht
    obtain ⟨δ,hδ,hδR⟩:=Metric.mem_nhds_iff.1 (hLim.eventually (Ioi_mem_nhds hρ1))
    refine ⟨δ,hδ,?_⟩
    intro z hz hzNear
    by_contra! hle
    have hEJ:E z∈J:=by
      by_cases h:(T z).re<η
      · have hu: R (T z)∈O:=hLowη _ (hTm hz) h
        rw [←hTE z hz]
        exact Or.inl (image_mono ball_subset_closedBall hu)
      · let n:ℤ:= ⌊(T z).im⌋
        let w:=T z+(-n:ℤ)*I
        have hwC:w∈C:=by
          apply mem_reProdIm.mpr
          change w.re∈Icc _ _∧w.im∈Icc _ _
          have hre:w.re=(T z).re:=by simp [w]
          have him:w.im=(T z).im-n:=by simp [w,sub_eq_add_neg]
          rw [hre,him]
          exact ⟨⟨(min_le_left _ _).trans (le_of_not_gt h),hle⟩,
            ⟨sub_nonneg.mpr (Int.floor_le _),by change Int.fract (T z).im≤1;exact (Int.fract_lt_one _).le⟩⟩
        have hwR:R w=R (T z):=strip_period_int A.period (hTm hz) (-n)
        exact Or.inr ⟨w,hwC,hwR.trans (hTE z hz)⟩
    have hRadArg:‖(a:ℂ)*annularExp z‖=a*Real.exp (2*Real.pi*z.re):=by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha,annularExp,Complex.norm_exp]
      congr 2
      simp [mul_re] <;> ring
    have hzBall:z.re∈ball m δ:=by rw [mem_ball,Real.dist_eq,abs_of_neg (by linarith [hz.2])];linarith
    have hgt:ρ<‖(a:ℂ)*annularExp z‖:=hRadArg.symm ▸ hδR hzBall
    exact not_lt_of_ge hgt.le (hρR _ (hEarg z hz) hEJ)
  exact ⟨⟨g,hgc,hgd,hgb,e,he,hg0.symm ▸ ha0,a,m,ha,hm,haE,T,hTd,hTi,hTm,hTE,hTp,hUpper⟩⟩

end GeneralMultibrot.ActualJordanAnnularOuterLift
