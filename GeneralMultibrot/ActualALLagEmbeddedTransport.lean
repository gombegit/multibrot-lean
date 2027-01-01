/- True whole lifted physical map in the small fixed normalized
embedded disks. The full sewn map is identified by the local
projection and the genuine compact anchor; no global injectivity.
Reconstructed proof source, pending kernel check. -/
module
public import GeneralMultibrot.ActualALLagEmbeddedDisks
public import GeneralMultibrot.ActualFilledReturnCommutation

@[expose] public section
open Set Filter Topology Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.ParameterRaysCore
open GeneralMultibrot.ActualPairedPhysicalStageTower GeneralMultibrot.ActualGRArbitraryPrefixGeometry
open GeneralMultibrot.ActualGRLocalReturnShrink GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.ActualNestedFilledEndInclusion GeneralMultibrot.ActualALPLRestrictionEmbedding
open GeneralMultibrot.ActualFilledReturnCommutation GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.PolynomialCovering
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 2500000
variable {d base:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
 {T:PhysicalTower d hd E c e base}{j:ℕ}{G:StageCyclicData T j}{V:Set ℂ}
 {A₀:FilledEnd (G.Y V 0) (G.K 0)}{N:ℕ}
 (A:PhysicalLagContext G V A₀ N)

def LagEmbeddedDisk.O {k:ℕ}(L:LagEmbeddedDisk A k):Set ℂ:=L.inc.G '' L.E.D

theorem LagEmbeddedDisk.subO {k:ℕ}(L:LagEmbeddedDisk A k):L.O A⊆(A.time.A k).D:=
  image_subset_iff.mpr L.inc.maps

theorem LagEmbeddedDisk.connO {k:ℕ}(L:LagEmbeddedDisk A k):IsPreconnected (L.O A):=
  L.E.Dsimply.isPathConnected.isConnected.isPreconnected.image _ L.inc.diff.continuousOn

/-- Exact inner compact coordinate of the embedded inverse. -/
theorem LagEmbeddedDisk.inverse_cap {k:ℕ}(L:LagEmbeddedDisk A k){x:ℂ}(hx:x∈G.K k)
    (hxD:x∈lagPhysicalDisk A k):
    (L.homeo.symm ⟨x,hxD⟩:ℂ)=(A.time.A k).H x:=by
  let B:=A.time.A k
  let z:=L.homeo.symm ⟨x,hxD⟩
  have hCx:B.H x∈B.C:=B.HC ▸ mem_image_of_mem B.H hx
  apply L.bij.injOn z.2 (L.cap hCx)
  rw [←L.proj z,show L.homeo z=⟨x,hxD⟩ from L.homeo.apply_symm_apply _,show B.Q (B.H x)=x from B.QH (B.KV hx)]

/-- General whole-map transport on the true embedded disks.  Only
the given *actual* physical commute, target cap and a genuine
compact anchor are used; all of the global return may be many-sheeted. -/
theorem actual_AL_embedded_lift_transport {k l:ℕ}(L:LagEmbeddedDisk A k)(M:LagEmbeddedDisk A l)
    {F P:ℂ→ℂ}(hF:Continuous F)
    (hFD:MapsTo F (lagPhysicalDisk A k) (lagPhysicalDisk A l))
    (hFK:MapsTo F (G.K k) (G.K l))
    (hP:ContinuousOn P (A.time.A k).D)
    (hPD:MapsTo P (A.time.A k).D (A.time.A l).D)
    (hPC:MapsTo P (A.time.A k).C (A.time.A l).C)
    (hQ:∀z∈(A.time.A k).D,(A.time.A l).Q (P z)=F ((A.time.A k).Q z)):
    MapsTo P (L.O A) (M.O A)∧
      ∀z:L.O A,P z=(M.homeo.symm ⟨F (L.homeo z),hFD (L.homeo z).2⟩:ℂ):=by
  classical
  let B:=(A.time.A l)
  let O:=L.O A
  let S:O→lagPhysicalDisk A l:=hFD.restrict ∘ L.homeo
  let W:O→ℂ:=fun z=>M.homeo.symm (S z)
  let Q:ℂ→ℂ:=fun z=>if hz:z∈O then W ⟨z,hz⟩ else 0
  have hW:Continuous W:=continuous_subtypeVal.comp
    (M.homeo.symm.continuous.comp (((hF.comp continuous_subtypeVal).subtype_mk _).comp L.homeo.continuous))
  have hWQ:∀z:O,Q z=W z:=by intro z;simp [Q,z.2]
  have hQc:ContinuousOn Q O:=by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hW.congr (fun z=>(hWQ z).symm)
  have hQm:MapsTo Q O (M.O A):=by
    intro z hz
    change Q z∈M.O A
    rw [show Q z = W ⟨z,hz⟩ from hWQ ⟨z,hz⟩]
    exact (M.homeo.symm (S ⟨z,hz⟩)).2
  have hEq:∀z∈O,B.Q (P z)=B.Q (Q z):=by
    intro z hz
    have he:B.Q (W ⟨z,hz⟩)=F (L.homeo ⟨z,hz⟩):=by
      rw [←M.proj,show M.homeo (M.homeo.symm (S ⟨z,hz⟩))=S ⟨z,hz⟩ from M.homeo.apply_symm_apply _]
      rfl
    rw [show Q z = W ⟨z,hz⟩ from hWQ ⟨z,hz⟩,he,hQ z (L.subO A hz),L.proj]
  obtain ⟨x,hx⟩:=(G.K_geometry k).2.2.2.nonempty
  let z:ℂ:=(A.time.A k).H x
  have hzC:z∈(A.time.A k).C:=(A.time.A k).HC ▸ mem_image_of_mem _ hx
  have hzO:z∈O:=L.cap hzC
  have hzQ:((L.homeo ⟨z,hzO⟩):ℂ)=x:=
    (L.proj _).trans ((A.time.A k).QH ((A.time.A k).KV hx))
  have hQcap:Q z∈B.C:=by
    have hFcap:F x∈G.K l:=hFK hx
    have he:Q z=B.H (F x):=by
      rw [show Q z = W ⟨z,hzO⟩ from hWQ ⟨z,hzO⟩]
      change (M.homeo.symm (S ⟨z,hzO⟩):ℂ)=_
      have hphys:(S ⟨z,hzO⟩:ℂ)=F x:=congrArg F hzQ
      exact (M.inverse_cap A (hphys.symm ▸ hFcap) (S ⟨z,hzO⟩).2).trans (congrArg B.H hphys)
    rw [he]
    exact B.HC ▸ mem_image_of_mem _ hFcap
  have hSame:=actual_filled_marked_compositions_equal B (L.connO A)
    (hP.mono (L.subO A)) hQc (hPD.mono (L.subO A) Subset.rfl) hEq hzO (hPC hzC) hQcap
  refine ⟨fun z hz=>(hSame hz).symm ▸ hQm hz,?_⟩
  intro w
  exact (hSame w.2).trans (hWQ w)

include A in
/-- The compact cap family is the literal selected full inverse in
the single fixed normalized coordinate, at every relative time. -/
theorem actual_lag_compact_return (k s:ℕ):
    MapsTo ((criticalIter d c)^[towerPeriod base T.q (j+1)*s]) (G.K (k+s)) (G.K k):=by
  let f:=criticalIter d c
  let g:=criticalIter d A.support.a
  let J:=A.support.J
  obtain ⟨_,hImg,hConj⟩:=A.normalized_iterate
  intro z hz
  have hM:J z∈g^[k+s] ⁻¹'(J '' G.K 0):=(hImg (k+s)).le (mem_image_of_mem J hz)
  have hEq:g^[k] (J (f^[towerPeriod base T.q (j+1)*s] z))∈J '' G.K 0:=by
    unfold J f g
    rw [hConj (k+s) s z hz,←iterate_add_apply]
    exact hM
  have hIn : J (f^[towerPeriod base T.q (j+1)*s] z) ∈ J '' G.K k := (hImg k).ge hEq
  obtain ⟨w,hw,he⟩ := hIn
  exact J.injective he ▸ hw

theorem actual_lag_disk_return (k s:ℕ):
    MapsTo ((criticalIter d c)^[towerPeriod base T.q (j+1)*s]) (lagPhysicalDisk A (k+s)) (lagPhysicalDisk A k)∧
      ∀z∈lagPhysicalDisk A (k+s),A.support.J ((criticalIter d c)^[towerPeriod base T.q (j+1)*s] z)=
        (criticalIter d A.support.a)^[s] (A.support.J z):=by
  induction s with
  | zero=>simp [MapsTo]
  | succ s ih=>
    obtain ⟨hU,hS⟩:=actual_lag_physical_disk_step A (k+s)
    constructor
    · intro z hz
      rw [Nat.mul_succ,iterate_add_apply]
      apply ih.1
      exact hS (by simpa only [Nat.add_assoc] using hz)
    · intro z hz
      have hz':z∈lagPhysicalDisk A (k+s+1):=by simpa only [Nat.add_assoc] using hz
      rw [Nat.mul_succ,iterate_add_apply,ih.2 _ (hS hz'),A.support.conjugacy _ (hU hz'),iterate_succ_apply]

/-- Exact chosen actual full return in each embedded model. -/
theorem actual_AL_lag_embedded_return_transport (k s:ℕ)(L:LagEmbeddedDisk A (k+s))(M:LagEmbeddedDisk A k)
    (R:MarkedReturn (A.time.A (k+s)) (A.time.A k)
      ((criticalIter d c)^[towerPeriod base T.q (j+1)*s]) (d^s)):
    MapsTo R.G (L.O A) (M.O A)∧
    ∀z:L.O A,R.G z=(M.homeo.symm
      ⟨((criticalIter d c)^[towerPeriod base T.q (j+1)*s]) (L.homeo z),(actual_lag_disk_return A k s).1 (L.homeo z).2⟩:ℂ):=
  actual_AL_embedded_lift_transport A L M (return_continuous d c _) (actual_lag_disk_return A k s).1
    (actual_lag_compact_return A k s) R.diff.continuousOn R.maps R.cap R.rel

end GeneralMultibrot.ActualALMeasuredSelection
