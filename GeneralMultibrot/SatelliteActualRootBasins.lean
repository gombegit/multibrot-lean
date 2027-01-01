/- Genuine general-degree parabolic phase basin record in Section 18.
The actual minimal period and critical-value convergence supply the complete
physical cyclic family; no petal enumeration or Jordan closure is assumed. -/
module
public import GeneralMultibrot.SatelliteTwoCoordsRoot
public import GeneralMultibrot.ParabolicBasinMultiplierOne
public import GeneralMultibrot.HyperbolicBoundaryJordan
public import GeneralMultibrot.ActualFirstReturnLifting
public import GeneralMultibrot.UnboundedPLYLinearize
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.FatouComponentCover GeneralMultibrot.ActualFirstReturnLifting
open GeneralMultibrot.ParabolicBasinPeriod GeneralMultibrot.ParabolicBasinMultiplierOne
open GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.LittleCycleDynamics GeneralMultibrot.SatelliteTwoCoords
namespace GeneralMultibrot.SatelliteTwoCoords
set_option maxHeartbeats 1800000

private lemma image_iterate_comm (f:ℂ→ℂ)(i j:ℕ)(U:Set ℂ) :
    f^[i] '' (f^[j] '' U)=f^[j] '' (f^[i] '' U) := by
  rw [←image_comp,←image_comp,←Function.iterate_add,←Function.iterate_add,Nat.add_comm]

theorem actual_root_basins {d p k h:ℕ}(hd:2≤d)(hk:2≤k)(hDiv:p∣h)
    {c b:ℂ}(hb:ExactPeriodicPoint d c b p)(hPrim:IsPrimitiveRoot (cycleMultiplier d c b p) k) :
    letI:GeneralMultibrot.UnboundedCuspTheory.CuspDegree:=⟨d,hd⟩
    Basins ⟨k,p*k,h,c⟩ := by
  letI : GeneralMultibrot.UnboundedCuspTheory.CuspDegree := ⟨d,hd⟩
  let N:=p*k
  let f:ℂ→ℂ:=criticalIter d c
  let F:ℂ→ℂ:=f^[N]
  let A:ℂ→ℂ:=f^[N-1]
  let U:=fatouComponent d c 0
  let V:=fatouComponent d c c
  have hN:0<N:=Nat.mul_pos hb.1 (by omega)
  have hfix:F b=b:=(show IsPeriodicPt f p b from hb.periodic.2).mul_const k
  have hμ:cycleMultiplier d c b N=1:=by
    dsimp [N]
    rw [cycleMultiplier_multiple hb.periodic,hPrim.pow_eq_one]
  obtain ⟨hc,hPeriod⟩:=actual_parabolic_basin_period_eq hd (by omega : 0<k) hb hPrim
  have hPerN:f^[N] '' V=V:=(hPeriod N).2 dvd_rfl
  have hMin:∀ j:ℕ,0<j→j<N→f^[j] '' V≠V:=by
    intro j hj hjN he
    exact (not_le_of_gt hjN) (Nat.le_of_dvd hj ((hPeriod j).1 he))
  obtain ⟨h0,hA,_,_,_,_,_⟩:=criticalValue_firstReturn_prefix hd hc hN hPerN hMin
  have hAimg:A '' V=U:=hA.image_eq
  have hfimg:f '' U=V:=by
    have he:=image_fatouComponent hd h0
    change f '' U=fatouComponent d c (f 0) at he
    have hfc:f 0=c:=by simp [f,criticalIter,zero_pow (by omega : d≠0)]
    rw [hfc] at he
    exact he
  have hPeriodU:∀ j:ℕ,f^[j] '' U=U ↔ N∣j := by
    intro j
    constructor
    · intro he
      apply (hPeriod j).1
      change f^[j] '' V=V
      rw [←hfimg]
      calc
        f^[j] '' (f '' U) = f^[j] '' (f^[1] '' U) := by rw [Function.iterate_one]
        _ = f^[1] '' (f^[j] '' U) := image_iterate_comm f j 1 U
        _ = f '' U := by rw [he,Function.iterate_one]
    · intro hj
      have he: f^[j] '' V=V:=(hPeriod j).2 hj
      rw [←hAimg,image_iterate_comm f j (N-1) V,he]
  have hFimg:F '' U=U:=(hPeriodU N).2 dvd_rfl
  let B:ℕ→Set ℂ:=fun i=>fatouComponent d c (f^[i] 0)
  have hB:∀ i,f^[i] '' U=B i:=fun i=>iterate_image_fatouComponent hd h0 i
  have hB0:∀ i,f^[i] 0∈interior (filledJuliaSet d c):=by
    intro i
    exact (connectedComponentIn_subset _ _ (hB i ▸ mem_image_of_mem _ (mem_connectedComponentIn h0)))
  have hBack' (i:ℕ)(hi:i<N):f^[N-i] '' B i=U:=by
    rw [←hB i,←image_comp,←Function.iterate_add,Nat.sub_add_cancel hi.le]
    exact hFimg
  have hDistinct : ∀ i<N,∀ j<N,i<j→B i≠B j := by
    intro i hi j hj hij he
    have h1:=hBack' i hi
    rw [he,←hB j,←image_comp,←Function.iterate_add] at h1
    have hdvd: N∣N-i+j:=(hPeriodU _).1 h1
    have hsub:N∣(N-i+j)-N:=Nat.dvd_sub hdvd dvd_rfl
    have hEq:(N-i+j)-N=j-i:=by omega
    rw [hEq] at hsub
    have hpos:0<j-i:=by omega
    have hlt:j-i<N:=by omega
    exact (not_le_of_gt hlt) (Nat.le_of_dvd hpos hsub)
  have hFinj:Function.Injective (fun t:Fin N=>B t.val):=by
    intro i j he
    by_contra hne
    have hval:i.val≠j.val:=fun h=>hne (Fin.ext h)
    rcases lt_or_gt_of_ne hval with h|h
    · exact hDistinct i.val i.isLt j.val j.isLt h he
    · exact hDistinct j.val j.isLt i.val i.isLt h he.symm
  have hFB:∀ i,F '' B i=B i:=by
    intro i
    rw [←hB i,image_iterate_comm f N i U,hFimg]
  have hCrit:∀ i<N,∃ z∈B i,deriv F z=0:=by
    intro i hi
    have hder (z:ℂ)(h:∃ j<N,f^[j] z=0):deriv F z=0:=by
      have hd0:((iteratedPolynomial d c N).derivative).eval z=0:=(iteratedPolynomial_derivative_eq_zero_iff hd c z N).2 h
      have he:F=(iteratedPolynomial d c N).eval:=funext fun x=>(iteratedPolynomial_eval d c x N).symm
      rw [he,(Polynomial.hasDerivAt (iteratedPolynomial d c N) z).deriv]
      exact hd0
    by_cases hi0:i=0
    · subst i
      exact ⟨0,mem_connectedComponentIn h0,hder 0 ⟨0,hN,rfl⟩⟩
    · have he:=hBack' i hi
      have hmem:(0:ℂ)∈f^[N-i] '' B i:=he.symm ▸ mem_connectedComponentIn h0
      obtain ⟨z,hz,hz0⟩:=hmem
      exact ⟨z,hz,hder z ⟨N-i,by omega,hz0⟩⟩
  obtain ⟨_,_,b',hfix',hμ',hConv⟩:=actual_criticalValue_basin_converges hd hN hfix hμ
  obtain ⟨s,hs⟩:=nonrepelling_periodic_iterates_same_orbit hd hb.periodic
    (show PeriodicPointOfPeriod d c b' N from ⟨hN,hfix'⟩)
    (by
      have he : ‖cycleMultiplier d c b p‖^k=1^k := by rw [←norm_pow,hPrim.pow_eq_one,norm_one,one_pow]
      exact ((pow_left_inj₀ (norm_nonneg _) zero_le_one (show k≠0 by omega)).1 he).le)
    (by rw [hμ',norm_one])
  have hb' : f^[s] b=b' := hs
  have hfixh: f^[h] b=b := (show IsPeriodicPt f p b from hb.periodic.2).trans_dvd hDiv
  let β:ℕ→ℂ:=fun i=>f^[i] (A b')
  have hβfix:∀ i,f^[h] (β i)=β i:=by
    intro i
    dsimp [β,A]
    rw [←hb',←Function.iterate_add_apply,←Function.iterate_add_apply,←Function.iterate_add_apply]
    rw [show h+i+(N-1)+s=i+(N-1)+s+h by omega,Function.iterate_add_apply,hfixh,Function.iterate_add_apply,Function.iterate_add_apply]
  have hCon0:∀ z∈U,Tendsto (fun j:ℕ=>F^[j] z) atTop (𝓝 (A b')):=by
    intro z hz
    obtain ⟨w,hw,hwz⟩:=hA.surjOn hz
    have hlim:=((iterate_holo d c (N-1)).continuous.tendsto b').comp (hConv w hw)
    refine hlim.congr fun j=>?_
    rw [←hwz]
    change A (F^[j] w)=F^[j] (A w)
    dsimp [A,F]
    rw [←Function.iterate_mul,←Function.iterate_add_apply,←Function.iterate_add_apply,Nat.add_comm]
  have hCon:∀ i,∀ z∈B i,Tendsto (fun j:ℕ=>F^[j] z) atTop (𝓝 (β i)):=by
    intro i z hz
    rw [←hB i] at hz
    obtain ⟨w,hw,hwz⟩:=hz
    have hlim:=((iterate_holo d c i).continuous.tendsto (A b')).comp (hCon0 w hw)
    refine hlim.congr fun j=>?_
    rw [←hwz]
    change f^[i] (F^[j] w)=F^[j] (f^[i] w)
    dsimp [F]
    rw [←Function.iterate_mul,←Function.iterate_add_apply,←Function.iterate_add_apply,Nat.add_comm]
  have hUniform:∀ i,TendstoLocallyUniformlyOn (fun j=>F^[j]) (fun _=>β i) atTop (B i):=by
    intro i
    have hBo:IsOpen (B i):=fatouComponent_isOpen d c _
    have hBi:(f^[i] 0)∈B i:=mem_connectedComponentIn (hB0 i)
    obtain ⟨K,hK⟩:=(isCompact_filledJuliaSet hd c).isBounded.exists_norm_le
    refine UnboundedPLYLin.tendstoLocallyUniformlyOn_const hBo isPreconnected_connectedComponentIn
      (fun z hz=>?_) hBi ?_ (hCon i)
    · obtain ⟨r,hr,hrB⟩:=Metric.isOpen_iff.1 hBo z hz
      refine ⟨r,hr,K,Eventually.of_forall (fun j=>⟨((iterate_holo d c N).iterate j).differentiableOn,fun w hw=>?_⟩)⟩
      have hMap:MapsTo F (B i) (B i):=fun x hx=>hFB i ▸ mem_image_of_mem F hx
      exact hK _ (interior_subset (connectedComponentIn_subset _ _ ((hMap.iterate j) (hrB hw))))
    · exact Filter.Eventually.frequently (f := 𝓝[≠] (f^[i] 0)) (nhdsWithin_le_nhds (hBo.mem_nhds hBi))
  exact ⟨fun t=>B t.val,fun t=>β t.val,hFinj,fun t=>⟨⟨f^[t.val] 0,hB0 t.val,rfl⟩,
    (by intro z hz; change F z∈B t.val; exact hFB t.val ▸ mem_image_of_mem F hz),hCrit t.val t.isLt,hUniform t.val,hβfix t.val⟩⟩

end GeneralMultibrot.SatelliteTwoCoords
