/- Actual critical parabolic basin conjugacy for general degree.
No continuous extension of a Riemann map to its boundary is assumed. -/
module
public import GeneralMultibrot.SatelliteActualRootBasins
public import GeneralMultibrot.SatelliteParabolicCoordinateOrbit
public import GeneralMultibrot.SatelliteRootModelDrift
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped ComplexConjugate
open GeneralMultibrot.FatouComponentCover GeneralMultibrot.CenterBasinChart
open GeneralMultibrot.ActualFirstReturnLifting GeneralMultibrot.ActualBasinBlaschke
open GeneralMultibrot.ParabolicBasinPeriod GeneralMultibrot.ParabolicBasinMultiplierOne
open GeneralMultibrot.SatelliteTwoCoords GeneralMultibrot.LittleCycleDynamics GeneralMultibrot.PolynomialCovering
namespace GeneralMultibrot.SatelliteParabolicDiskModel
set_option maxHeartbeats 1800000

theorem actual_root_model {d p k:ℕ}(hd:2≤d)(hk:2≤k)
    {c b:ℂ}(hb:ExactPeriodicPoint d c b p)(hPrim:IsPrimitiveRoot (cycleMultiplier d c b p) k) :
    let n:=p*k
    ∃ Φ,Conf Φ (fatouComponent d c 0) ∧ Φ I=0 ∧
      ∀ z∈Hp,(criticalIter d c)^[n] (Φ z)=Φ (rootHalfPlaneModel d z) := by
  intro n
  let f:=criticalIter d c
  let F:=f^[n]
  let A:=f^[n-1]
  let U:=fatouComponent d c 0
  let V:=fatouComponent d c c
  have hn:0<n:=Nat.mul_pos hb.1 (by omega)
  have hfix:F b=b:=(show IsPeriodicPt f p b from hb.periodic.2).mul_const k
  have hμ:cycleMultiplier d c b n=1:=by
    dsimp [n]
    rw [cycleMultiplier_multiple hb.periodic,hPrim.pow_eq_one]
  obtain ⟨hc,hPeriod⟩:=actual_parabolic_basin_period_eq hd (by omega : 0<k) hb hPrim
  have hPerN:f^[n] '' V=V:=(hPeriod n).2 dvd_rfl
  have hMin:∀ j:ℕ,0<j→j<n→f^[j] '' V≠V:=by
    intro j hj hjN he
    exact (not_le_of_gt hjN) (Nat.le_of_dvd hj ((hPeriod j).1 he))
  obtain ⟨h0,hA,_,_,_,_,_⟩:=criticalValue_firstReturn_prefix hd hc hn hPerN hMin
  have h0U:0∈U:=mem_connectedComponentIn h0
  have hfimg:f '' U=V:=by
    have he:=image_fatouComponent hd h0
    change f '' U=fatouComponent d c (f 0) at he
    have hfc:f 0=c:=by simp [f,criticalIter,zero_pow (by omega : d≠0)]
    rw [hfc] at he
    exact he
  have hFimg:F '' U=U:=by
    have hEq:F=A∘f:=by
      dsimp [F,A]
      conv_lhs => rw [show n=(n-1)+1 by omega,Function.iterate_succ]
    rw [hEq,image_comp,hfimg]
    exact hA.image_eq
  have hF:MapsTo F U U:=fun z hz=>hFimg ▸ mem_image_of_mem F hz
  obtain ⟨_,_,b',hfix',hμ',hConv⟩:=actual_criticalValue_basin_converges hd hn hfix hμ
  have hβfix:F (A b')=A b':=by
    dsimp [F,A]
    rw [←Function.iterate_add_apply,Nat.add_comm,Function.iterate_add_apply]
    exact congrArg A hfix'
  have hβμ:cycleMultiplier d c (A b') n=1:=by
    exact (cycleMultiplier_periodic_shift (show PeriodicPointOfPeriod d c b' n from ⟨hn,hfix'⟩) (n-1)).trans hμ'
  have hConU:∀ z∈U,Tendsto (fun j:ℕ=>F^[j] z) atTop (𝓝 (A b')):=by
    intro z hz
    obtain ⟨w,hw,hwz⟩:=hA.surjOn hz
    have hlim:=((iterate_holo d c (n-1)).continuous.tendsto b').comp (hConv w hw)
    refine hlim.congr fun j=>?_
    rw [←hwz]
    change A (F^[j] w)=F^[j] (A w)
    dsimp [A,F]
    rw [←Function.iterate_mul,←Function.iterate_add_apply,←Function.iterate_add_apply,Nat.add_comm]
  obtain ⟨G⟩:=fatou_basin_disc hd c 0 h0
  obtain ⟨v,η,hv,hη,hB⟩:=actual_critical_periodic_blaschke hd hc hn hPerN hMin G
  let w:ℕ→ℂ:=fun j=>G.φ (F^[j] 0)
  have hwU:∀ j,F^[j] 0∈U:=fun j=>(hF.iterate j) h0U
  have hwB:∀ j,w j∈ball (0:ℂ) 1:=fun j=>G.normφ.mapsTo (hwU j)
  obtain ⟨hw,hrad,hρ⟩:=actual_parabolic_disk_steps hd hn hβfix hβμ h0 hFimg hConU G
  have hStep:∀ j,w (j+1)=m (-v) (η*w j^d):=by
    intro j
    have he:=hB (w j) (hwB j)
    rw [show G.ψ (w j)=F^[j] 0 from G.inv.2 (hwU j)] at he
    rw [←he]
    change G.φ (F^[j] (F 0))=G.φ (F (F^[j] 0))
    rw [←Function.iterate_succ_apply,Function.iterate_succ_apply']
  obtain ⟨u,hu,hUFix,hlim⟩:=blaschke_boundary_limit hd hv hη w hw hStep hrad hρ
  obtain ⟨a,β,ha,hGlobal,hyp⟩:=normalized_actual_orbit hd hv hη hu hUFix w hw hStep hlim hρ
  obtain ⟨hq,hqstep,hqinf,hqρ⟩:=hyp
  obtain ⟨ha1,hβ0⟩:=actual_model_drift (by omega : 0<d) ha hq hqstep hqinf hqρ
  let Φ:ℂ→ℂ:=fun z=>G.ψ (u*chi z)
  have hu':conj u*u=1:=unit_conj_mul hu
  have hu'' :u*conj u=1:=by rw [mul_comm,hu']
  have hu0:u≠0:=by intro he;rw [he,norm_zero] at hu;norm_num at hu
  have hΦD:MapsTo (fun z=>u*chi z) Hp (ball (0:ℂ) 1):=by
    intro z hz
    rw [mem_ball_zero_iff,norm_mul,hu,one_mul]
    exact mem_ball_zero_iff.1 (chi_mem hz)
  have hΦ:Conf Φ U:=by
    refine ⟨G.ψholo.comp (chi_diff.const_mul u) hΦD,?_,?_⟩
    · intro z hz z' hz' hEq
      apply chi_inj hz hz'
      exact mul_left_cancel₀ hu0 (G.ψbij.injOn (hΦD hz) (hΦD hz') hEq)
    · refine Subset.antisymm (image_subset_iff.2 (G.ψbij.mapsTo.comp hΦD)) ?_
      intro x hx
      obtain ⟨s,hs,hse⟩:=G.ψbij.surjOn hx
      have hs':conj u*s∈ball (0:ℂ) 1:=by
        rw [mem_ball_zero_iff,norm_mul,norm_conj,hu,one_mul];exact mem_ball_zero_iff.1 hs
      refine ⟨cay (conj u*s),cay_mem hs',?_⟩
      dsimp [Φ]
      rw [chi_cay hs',←mul_assoc,hu'',one_mul,hse]
  refine ⟨Φ,hΦ,by simp [Φ,chi_I,G.ψ0],?_⟩
  intro z hz
  have hBz:=hB _ (hΦD hz)
  have hR:conj u*m (-v) (η*(u*chi z)^d)∈ball (0:ℂ) 1:=by
    rw [mem_ball_zero_iff,norm_mul,norm_conj,hu,one_mul]
    rw [←hBz]
    exact mem_ball_zero_iff.1 (G.normφ.mapsTo (hF (G.ψbij.mapsTo (hΦD hz))))
  have hCay:=hGlobal z hz
  rw [ha1,hβ0,ofReal_one,one_mul,ofReal_zero,add_zero] at hCay
  have hEq:=congrArg chi hCay
  rw [chi_cay hR] at hEq
  change F (G.ψ (u*chi z))=G.ψ (u*chi (rootHalfPlaneModel d z))
  rw [←hEq,←mul_assoc,hu'',one_mul,←hBz]
  symm
  exact G.inv.2 (hF (G.ψbij.mapsTo (hΦD hz)))
end GeneralMultibrot.SatelliteParabolicDiskModel
