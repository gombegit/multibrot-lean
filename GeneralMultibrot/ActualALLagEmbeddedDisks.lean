/- Reconstructed all-depth actual physical model disk embedding.
The genuine sewn projection is injective only on the particular
embedded smaller disks. No global injection or independently
chosen normalization is used. Recovery source, pending checking. -/
module
public import GeneralMultibrot.ActualALPhysicalLagContext
public import GeneralMultibrot.ActualALPLRestrictionEmbedding
public import GeneralMultibrot.CanonicalActualInjectiveCompression

@[expose] public section
open Set Filter Topology Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.ParameterRaysCore
open GeneralMultibrot.ActualPairedPhysicalStageTower GeneralMultibrot.ActualGRArbitraryPrefixGeometry
open GeneralMultibrot.ActualGRLocalReturnShrink GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.ActualNestedFilledEndInclusion GeneralMultibrot.ActualALPLRestrictionEmbedding
open GeneralMultibrot.ActualALModelFilledPair GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.UnboundedEquipotentialRiemann GeneralMultibrot.ActualDynamicalBoettcher
noncomputable section
open GeneralMultibrot.ActualMarkedPreimageIsolation (iterate_preimage_bounded)
open GeneralMultibrot.ActualPhaseAFlowerGrowth (actualFlower)
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 3000000
variable {d base:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
 {T:PhysicalTower d hd E c e base}{j:ℕ}{G:StageCyclicData T j}{V:Set ℂ}
 {A₀:FilledEnd (G.Y V 0) (G.K 0)}{N:ℕ}
 (A:PhysicalLagContext G V A₀ N)

def lagModelHeight :ℝ:=A.support.H/(d:ℝ)^N

theorem lagModelHeight_pos:0<lagModelHeight A:=div_pos A.support.pos (pow_pos (by positivity) _)

def lagModelDisk (k:ℕ):Set ℂ:=
  {z|greenPotential d A.support.a z<lagModelHeight A/(d:ℝ)^k}

def lagPhysicalDisk (k:ℕ):Set ℂ:=A.support.J ⁻¹' lagModelDisk A k

theorem lag_physical_disk_zero_sub :lagPhysicalDisk A 0⊆A.support.P.L.V:=by
  intro z hz
  rw [A.support.Veq]
  change greenPotential d A.support.a (A.support.J z)<A.support.H
  change greenPotential d A.support.a (A.support.J z)<lagModelHeight A/(d:ℝ)^0 at hz
  rw [pow_zero,div_one] at hz
  exact hz.trans_le (div_le_self A.support.pos.le (one_le_pow₀ (by exact_mod_cast (show 1≤d by omega))))

theorem lag_physical_disk_nested (k:ℕ):lagPhysicalDisk A k⊆lagPhysicalDisk A 0:=by
  intro z hz
  change greenPotential d A.support.a (A.support.J z)<lagModelHeight A/(d:ℝ)^k at hz
  change greenPotential d A.support.a (A.support.J z)<lagModelHeight A/(d:ℝ)^0
  rw [pow_zero,div_one]
  exact hz.trans_le (div_le_self (lagModelHeight_pos A).le (one_le_pow₀ (by exact_mod_cast (show 1≤d by omega))))

theorem actual_lag_physical_disk_step (k:ℕ):
    lagPhysicalDisk A (k+1)⊆A.support.P.L.U∧
    MapsTo ((criticalIter d c)^[towerPeriod base T.q (j+1)]) (lagPhysicalDisk A (k+1)) (lagPhysicalDisk A k):=by
  let J:=A.support.J
  let g:=criticalIter d A.support.a
  let H:=lagModelHeight A
  let F:=((criticalIter d c)^[towerPeriod base T.q (j+1)])
  have hdR:0<(d:ℝ):=by exact_mod_cast (show 0<d by omega)
  have hp:0<(d:ℝ)^k:=pow_pos hdR _
  have he:(d:ℝ)*(H/(d:ℝ)^(k+1))=H/(d:ℝ)^k:=by
    rw [pow_succ]
    field_simp
  have hsub:lagPhysicalDisk A (k+1)⊆A.support.P.L.U:=by
    intro z hz
    rw [A.support.Ueq]
    change greenPotential d A.support.a (J z)<A.support.H/(d:ℝ)
    change greenPotential d A.support.a (J z)<H/(d:ℝ)^(k+1) at hz
    rw [pow_succ,mul_comm ((d:ℝ)^k),div_mul_eq_div_div] at hz
    have hHle:H≤A.support.H:=div_le_self A.support.pos.le (one_le_pow₀ (by exact_mod_cast (show 1≤d by omega)))
    exact (hz.trans_le (div_le_self (div_nonneg (lagModelHeight_pos A).le hdR.le)
      (one_le_pow₀ (by exact_mod_cast (show 1≤d by omega))))).trans_le
      (div_le_div_of_nonneg_right hHle hdR.le)
  refine ⟨hsub,?_⟩
  intro z hz
  change greenPotential d A.support.a (J (F z))<H/(d:ℝ)^k
  rw [A.support.conjugacy _ (hsub hz),greenPotential_step d hd,←he]
  exact mul_lt_mul_of_pos_left hz hdR

/-- Conjugacy on the entire selected open model restriction, not
merely on the compact filled Julia set. -/
theorem actual_lag_physical_disk_iterate (k:ℕ):
    MapsTo ((criticalIter d c)^[towerPeriod base T.q (j+1)*k]) (lagPhysicalDisk A k) (lagPhysicalDisk A 0) ∧
    (∀z∈lagPhysicalDisk A k,A.support.J ((criticalIter d c)^[towerPeriod base T.q (j+1)*k] z)=
      (criticalIter d A.support.a)^[k] (A.support.J z)):=by
  induction k with
  | zero=>simp [MapsTo]
  | succ k ih=>
    obtain ⟨hU,hS⟩:=actual_lag_physical_disk_step A k
    constructor
    · intro z hz
      rw [Nat.mul_succ,iterate_add_apply]
      exact ih.1 (hS hz)
    · intro z hz
      rw [Nat.mul_succ,iterate_add_apply,ih.2 _ (hS hz),A.support.conjugacy _ (hU hz),iterate_succ_apply]

/-- Every model disk contains its entire inflated compact hole
and avoids every other coarse hole at the indicated return. -/
theorem actual_lag_physical_disk_geometry (k:ℕ):
    IsOpen (lagPhysicalDisk A k)∧IsSimplyConnected (lagPhysicalDisk A k)∧
    IsBounded (lagPhysicalDisk A k)∧G.K k⊆lagPhysicalDisk A k∧
    lagPhysicalDisk A k\G.K k⊆G.Y V k:=by
  let J:=A.support.J
  let W:=lagPhysicalDisk A k
  let n:=towerPeriod base T.q (j+1)
  let F:=((criticalIter d c)^[n*k])
  let B:=⋃i,actualFlower G.R.L i
  have hPos:0<lagModelHeight A/(d:ℝ)^k:=div_pos (lagModelHeight_pos A) (pow_pos (by positivity) _)
  obtain ⟨ho,hs,hb⟩:=actual_green_sublevel_properties hd A.support.ha.1 hPos
  have hWb:IsBounded W:=A.support.P.bounded.subset ((lag_physical_disk_nested A k).trans (lag_physical_disk_zero_sub A))
  have hK: G.K k⊆W:=by
    intro z hz
    have h:J z∈filledJuliaSet d A.support.a:=A.support.image ▸ mem_image_of_mem J (A.capSub k hz)
    change greenPotential d A.support.a (J z)<_
    rw [greenPotential_zero_of_mem_filled hd h]
    exact hPos
  refine ⟨ho.preimage J.continuous,J.isSimplyConnected_preimage.mpr hs,hWb,hK,?_⟩
  intro z hz
  obtain ⟨hMap,hConj⟩:=actual_lag_physical_disk_iterate A k
  have hP:F z∈A.support.P.L.V:=lag_physical_disk_zero_sub A (hMap hz.1)
  change F z∈V\B
  refine ⟨A.support.Vsub hP,?_⟩
  intro hBz
  have hCap:F z∈G.K 0:=by
    by_contra he
    exact disjoint_left.1 A.support.noOther hP ⟨hBz,he⟩
  obtain ⟨_,hImage,_⟩:=A.normalized_iterate
  have hPre:J z∈((criticalIter d A.support.a)^[k])⁻¹'(J '' G.K 0):=by
    change (criticalIter d A.support.a)^[k] (J z)∈J '' G.K 0
    rw [←hConj z hz.1]
    exact mem_image_of_mem J hCap
  obtain ⟨w,hw,he⟩:=(hImage k).symm ▸ hPre
  exact hz.2 (J.injective he ▸ hw)

structure LagEmbeddedDisk (k:ℕ) where
  E:FilledEnd (lagPhysicalDisk A k\G.K k) (G.K k)
  inc:NestedInclusion E (A.time.A k)
  inj:InjOn inc.G E.D
  openO:IsOpen (inc.G '' E.D)
  cap:(A.time.A k).C⊆inc.G '' E.D
  marks:∀T⊆G.K k,inc.G '' (E.H '' T)=(A.time.A k).H '' T
  bij:BijOn (A.time.A k).Q (inc.G '' E.D) (lagPhysicalDisk A k)
  homeo:(inc.G '' E.D)≃ₜ lagPhysicalDisk A k
  proj:∀z:(inc.G '' E.D),(homeo z:ℂ)=(A.time.A k).Q z
  comp:InjectiveDiskCompression (A.time.A k).D (A.time.A k).C (inc.G '' E.D)

/-- The complete fixed-normalization family of open physical
embeddings into the same actual chosen all-time sewn tower. -/
theorem actual_AL_lag_embedded_disk (hVb:IsBounded V)(k:ℕ):
    Nonempty (LagEmbeddedDisk A k):=by
  classical
  let B:=A.time.A k
  let W:=lagPhysicalDisk A k
  obtain ⟨hWo,hWs,hWb,hKW,hY⟩:=actual_lag_physical_disk_geometry A k
  obtain ⟨hKc,hKn,hKf,hNt⟩:=G.K_geometry k
  have hAvoid:G.Y V k⊆(G.K k)ᶜ:=by
    intro z hz hzK
    have hMem:=connectedComponentIn_subset _ _ hzK
    exact hz.2 (mem_iUnion.mpr ⟨_,hMem⟩)
  have hYb:IsBounded (G.Y V k):=(iterate_preimage_bounded hd c _ hVb).subset
    (preimage_mono sdiff_subset)
  obtain ⟨U⟩:=actual_AL_filled_one_hole_disk hWo hWs hWb hKc hKn hKf hNt hKW
  obtain ⟨L,hLi,hLo,hCa,hMarks,hBij⟩:=actual_AL_one_hole_embedding U B
    hWo hWs hWb hKc hKn hKf hNt hKW hY hAvoid hYb
  let O:=L.G '' U.D
  have hOD:O⊆B.D:=image_subset_iff.mpr L.maps
  let Q:O→W:=hBij.mapsTo.restrict
  have hQinj:Injective Q:=fun x y he=>Subtype.ext (hBij.injOn x.2 y.2 (congrArg Subtype.val he))
  have hQsurj:Surjective Q:=by
    intro w
    obtain ⟨z,hz,he⟩:=hBij.surjOn w.2
    exact ⟨⟨z,hz⟩,Subtype.ext he⟩
  have hQdiff:DifferentiableOn ℂ B.Q O:=B.Qdiff.mono hOD
  have hQcont:Continuous Q:=((continuousOn_iff_continuous_domRestrict.mp hQdiff.continuousOn).subtype_mk _)
  have hQopen:IsOpenMap Q:=by
    intro S hS
    let P:Set ℂ:=(Subtype.val:O→ℂ) '' S
    have hPo:IsOpen P:=hLo.isOpenMap_subtype_val _ hS
    have hPO:P⊆O:=fun z hz=>by obtain ⟨w,hw,rfl⟩:=hz;exact w.2
    have hIm:IsOpen (B.Q '' P):=TauCeti.isOpen_image_of_differentiableOn_of_injOn hPo (hQdiff.mono hPO) (hBij.injOn.mono hPO)
    have he:Q '' S=(Subtype.val:W→ℂ)⁻¹'(B.Q '' P):=by
      ext z
      constructor
      · rintro ⟨w,hw,rfl⟩
        exact ⟨w,⟨w,hw,rfl⟩,rfl⟩
      · rintro ⟨x,⟨w,hw,rfl⟩,he⟩
        exact ⟨w,hw,Subtype.ext he⟩
    rw [he]
    exact hIm.preimage continuous_subtype_val
  let F:O≃ₜW:=(Equiv.ofBijective Q ⟨hQinj,hQsurj⟩).toHomeomorphOfContinuousOpen hQcont hQopen
  have hCf:IsPreconnected B.Cᶜ:=by
    rw [←B.HC,←B.H.image_compl]
    exact hKf.image _ B.H.continuous.continuousOn
  have hCc:IsPreconnected B.C:=by
    rw [←B.HC]
    exact hKn.image _ B.H.continuous.continuousOn
  have hCn:B.C.Nontrivial:=by rw [←B.HC];exact hNt.image B.H.injective
  obtain ⟨C⟩:=actual_injective_disk_compression B.Dopen B.Dsimply B.Dbounded B.Ccompact hCc hCf hCn B.CD hLo hCa
  exact ⟨⟨U,L,hLi,hLo,hCa,hMarks,hBij,F,fun _=>rfl,C⟩⟩

end GeneralMultibrot.ActualALMeasuredSelection
