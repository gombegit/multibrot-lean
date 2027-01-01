/- Exact all-depth model restriction inside the real sewn dynamics.
The whole inverse image of the smaller embedded target is exactly
the actual smaller source: its d^s model fibers exhaust the true
d^s regular sewn fibers. All compact cap fibers stay in the source
embedding. Reconstructed proof source; kernel recheck pending. -/
module
public import GeneralMultibrot.ActualALLagEmbeddedTransport
public import GeneralMultibrot.ActualFilledPairChildCycle

@[expose] public section
open Set Filter Topology Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.ParameterRaysCore
open GeneralMultibrot.ActualPairedPhysicalStageTower GeneralMultibrot.ActualGRArbitraryPrefixGeometry
open GeneralMultibrot.ActualGRLocalReturnShrink GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.ActualPeriodicPhysicalEndTower GeneralMultibrot.ActualFineIslandComponentChain
open GeneralMultibrot.ActualNestedFilledEndInclusion
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.ActualNormalizedFilledEnd
noncomputable section
open GeneralMultibrot.ActualPhaseAFlowerGrowth (actualFlower)
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 3000000
variable {d base:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
 {T:PhysicalTower d hd E c e base}{j:ℕ}{G:StageCyclicData T j}{V:Set ℂ}
 {A₀:FilledEnd (G.Y V 0) (G.K 0)}{N:ℕ}
 (A:PhysicalLagContext G V A₀ N)

/-- The true model images of all selected coarse compact holes
retain the whole model critical orbit. -/
theorem actual_lag_model_postcritical_in_cap (k r:ℕ):
    (criticalIter d A.support.a)^[r] 0∈A.support.J '' G.K k:=by
  let J:=A.support.J
  let g:=criticalIter d A.support.a
  let f:=criticalIter d c
  let n:=towerPeriod base T.q (j+1)
  obtain ⟨_,hImg,hConj⟩:=A.normalized_iterate
  have hBase(t:ℕ):g^[t] 0∈J '' G.K 0:=by
    have hRot:=actual_full_cycle_iterate_return (finRotate n) (GeneralMultibrot.ActualPhaseAFinePeriodicDegree.actual_finRotate_full_cycle G.per.1) t G.center
    rw [Nat.mul_comm] at hRot
    have hF:f^[n*t] 0∈G.K 0:=by
      rw [G.baseCap]
      simpa only [hRot] using actual_cycle_iterate_maps (finRotate n) (actualFlower G.R.L) G.maps (n*t) G.center G.centerZero
    rw [←A.support.zero,←hConj 0 t 0 A.zero]
    exact mem_image_of_mem J hF
  rw [hImg k]
  change g^[k] (g^[r] 0)∈J '' G.K 0
  rw [←iterate_add_apply]
  exact hBase (k+r)

/-- The actual model-return exponent provides the exact whole
fiber count of the restriction, measured in the sewn source. -/
theorem actual_AL_lag_embedded_return_fibers (k s:ℕ)
    (L:LagEmbeddedDisk A (k+s))(M:LagEmbeddedDisk A k)
    (R:MarkedReturn (A.time.A (k+s)) (A.time.A k)
      ((criticalIter d c)^[towerPeriod base T.q (j+1)*s]) (d^s))
    {w:ℂ}(hw:w∈M.O A)(hwc:w∉(A.time.A k).C):
    {z:ℂ|z∈L.O A∧R.G z=w}.ncard=d^s:=by
  let J:=A.support.J
  let g:=criticalIter d A.support.a
  let F:=((criticalIter d c)^[towerPeriod base T.q (j+1)*s])
  let B:=A.time.A k
  let C:=A.time.A (k+s)
  let x:ℂ:=M.homeo ⟨w,hw⟩
  have hx:x∈lagPhysicalDisk A k:=(M.homeo ⟨w,hw⟩).2
  have hxQ:x=B.Q w:=M.proj _
  have hxK:x∉G.K k:=by
    intro hK
    have he:(M.homeo.symm ⟨x,hx⟩:ℂ)=B.H x:=M.inverse_cap A hK hx
    have he':(M.homeo.symm ⟨x,hx⟩:ℂ)=w:=congrArg Subtype.val (M.homeo.symm_apply_apply ⟨w,hw⟩)
    have hwEq:w=B.H x:=he'.symm.trans he
    rw [hwEq] at hwc
    exact hwc (B.HC ▸ mem_image_of_mem B.H hK)
  have hxReg:J x∉criticalValueSet d A.support.a s:=by
    rintro ⟨v,hv,he⟩
    have hP:J x∈J '' G.K k:=he ▸ actual_lag_model_postcritical_in_cap A k v
    obtain ⟨y,hy,hey⟩:=hP
    exact hxK (J.injective hey ▸ hy)
  obtain ⟨hFD,hConj⟩:=actual_lag_disk_return A k s
  obtain ⟨hR,hRl⟩:=actual_AL_lag_embedded_return_transport A k s L M R
  let Q:Set ℂ:={z|z∈L.O A∧R.G z=w}
  let U:Set ℂ:={z|g^[s] z=J x}
  let P:=J∘C.Q
  have hPi:InjOn P Q:=fun u hu v hv he=>L.bij.injOn hu.1 hv.1 (J.injective he)
  have hImage:P '' Q=U:=by
    ext v
    constructor
    · rintro ⟨z,hz,rfl⟩
      change g^[s] (J (C.Q z))=J x
      have hzD:C.Q z∈lagPhysicalDisk A (k+s):=L.bij.mapsTo hz.1
      rw [←hConj _ hzD,←R.rel z (L.subO A hz.1),hz.2,←hxQ]
    · intro hv
      change g^[s] v=J x at hv
      let u:=J.symm v
      have huJ:J u=v:=J.apply_symm_apply _
      have huD:u∈lagPhysicalDisk A (k+s):=by
        have hP:0<(d:ℝ)^s:=pow_pos (by positivity) _
        have hH:(d:ℝ)^s*(lagModelHeight A/(d:ℝ)^(k+s))=lagModelHeight A/(d:ℝ)^k:=by
          rw [pow_add]
          field_simp
        have hxG:greenPotential d A.support.a (J x)<lagModelHeight A/(d:ℝ)^k:=hx
        rw [←hv,greenPotential_iterate d hd,←hH] at hxG
        change greenPotential d A.support.a (J u)<lagModelHeight A/(d:ℝ)^(k+s)
        rw [huJ]
        exact (mul_lt_mul_iff_right₀ hP).mp hxG
      let z:ℂ:=L.homeo.symm ⟨u,huD⟩
      have hzO:z∈L.O A:=(L.homeo.symm ⟨u,huD⟩).2
      have hzQ:C.Q z=u:=by
        rw [←L.proj (L.homeo.symm ⟨u,huD⟩),L.homeo.apply_symm_apply]
      have hzF:F u=x:=J.injective (by rw [hConj _ huD,huJ,hv])
      have hzR:R.G z=w:=by
        apply M.bij.injOn (hR hzO) hw
        rw [R.rel _ (L.subO A hzO),hzQ]
        exact hzF.trans hxQ
      exact ⟨z,⟨hzO,hzR⟩,by change J (C.Q z)=v;rw [hzQ,huJ]⟩
  calc
    Q.ncard=(P '' Q).ncard:=hPi.ncard_image.symm
    _=U.ncard:=congrArg Set.ncard hImage
    _=d^s:=by
      change Nat.card {z:ℂ//g^[s] z=J x}=d^s
      exact iterate_fiber_natCard (by omega) A.support.a s (J x) hxReg

/-- The actual complete embedded source is the ENTIRE actual full
sewn inverse of the smaller target. -/
theorem actual_AL_lag_embedded_return_exact (k s:ℕ)
    (L:LagEmbeddedDisk A (k+s))(M:LagEmbeddedDisk A k)
    (R:MarkedReturn (A.time.A (k+s)) (A.time.A k)
      ((criticalIter d c)^[towerPeriod base T.q (j+1)*s]) (d^s)):
    (A.time.A (k+s)).D∩R.G⁻¹'(M.O A)=L.O A:=by
  have hMap:MapsTo R.G (L.O A) (M.O A):=(actual_AL_lag_embedded_return_transport A k s L M R).1
  refine subset_antisymm ?_ (fun z hz=>⟨L.subO A hz,hMap hz⟩)
  rintro z ⟨hz,hRz⟩
  by_cases hC:R.G z∈(A.time.A k).C
  · have hzC:z∈(A.time.A (k+s)).C:=by
      by_contra he
      exact (R.ann ⟨hz,he⟩).2 hC
    exact L.cap hzC
  · let Q:Set ℂ:={v|v∈L.O A∧R.G v=R.G z}
    let U:Set ℂ:={v|v∈(A.time.A (k+s)).D∧R.G v=R.G z}
    have hQ:Q.ncard=d^s:=actual_AL_lag_embedded_return_fibers A k s L M R hRz hC
    have hU:U.ncard=d^s:=R.count _ ⟨R.maps hz,hC⟩
    have hf:U.Finite:=Set.finite_of_ncard_ne_zero (by rw [hU];positivity)
    have hSub:Q⊆U:=fun v hv=>⟨L.subO A hv.1,hv.2⟩
    have he:Q=U:=Set.eq_of_subset_of_ncard_le hSub (by rw [hQ,hU]) hf
    exact (he.symm ▸ (show z∈U from ⟨hz,rfl⟩)).1

end GeneralMultibrot.ActualALMeasuredSelection
