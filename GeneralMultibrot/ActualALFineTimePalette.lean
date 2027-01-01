/- Reconstructed actual model-to-physical fine palette. All preimage
components come from the genuine finite polynomial census and the
same exact normalized conjugacy on the selected compact support.
Pending fresh kernel check. -/
module
public import GeneralMultibrot.ActualALCoherentTimeTower
public import GeneralMultibrot.CanonicalActualFineIslandFamily

@[expose] public section
open Set Function Topology Complex
open GeneralMultibrot GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualPairedPhysicalStageTower
open GeneralMultibrot.ActualGRArbitraryPrefixGeometry GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.PolynomialCovering
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 2500000
variable {d base:ℕ}{hd:2≤d}{E:ExteriorData d}{c e a:ℂ}
  {T:PhysicalTower d hd E c e base}{j:ℕ}{G:StageCyclicData T j}{V:Set ℂ}
  {A₀:FilledEnd (G.Y V 0) (G.K 0)}

structure FineTimePalette {p:ℕ}(hd:2≤d)
    (time:CoherentTimeTower G V A₀)(J:ℂ≃ₜℂ)(C:Fin p→Set ℂ)(k t:ℕ) where
  m:ℕ
  count:2≤m
  index:Fin m→Fin p
  D:Fin m→Set ℂ
  L:Fin m→Set ℂ
  z:Fin m→ℂ
  modelComp:∀l,(criticalIter d a)^[t] (z l)∈J '' C (index l)∧
    L l=connectedComponentIn (((criticalIter d a)^[t])⁻¹'(J '' C (index l))) (z l)
  image:∀l,J '' D l=L l
  compact:∀l,IsCompact (D l)
  conn:∀l,IsPreconnected (D l)
  full:∀l,IsPreconnected (D l)ᶜ
  nontrivial:∀l,(D l).Nontrivial
  disjoint:Pairwise (Disjoint on D)
  sub:∀l,D l⊆G.K k
  maps:∀l,MapsTo ((criticalIter d c)^[towerPeriod base T.q (j+1)*t]) (D l) (C (index l))
  modelUnion:(⋃l,L l)=((criticalIter d a)^[t])⁻¹'(⋃i,J '' C i)
  physicalUnion:(⋃l,D l)=G.K k∩((criticalIter d c)^[towerPeriod base T.q (j+1)*t])⁻¹'(⋃i,C i)
  sewnUnion:(⋃l,(time.A k).H '' D l)=(time.A k).H '' (G.K k∩((criticalIter d c)^[towerPeriod base T.q (j+1)*t])⁻¹'(⋃i,C i))

/-- Construct the actual complete relative palette at arbitrary time t,
inside the actual chosen inflated physical compact cap. The normalized
conjugacy and exact selected cap identity are physical conclusions
of the marked-return context; this theorem does not assume a symbolic
inverse component dictionary. -/
theorem actual_AL_fine_time_palette {p:ℕ}(time:CoherentTimeTower G V A₀)
    (J:ℂ≃ₜℂ)(C:Fin p→Set ℂ)(k t:ℕ)(hp:2≤p)
    (hC:∀i,C i⊆G.K 0)(hCc:∀i,IsCompact (C i))(hCconn:∀i,IsPreconnected (C i))
    (hCf:∀i,IsPreconnected (C i)ᶜ)(hCn:∀i,(C i).Nontrivial)(hCd:Pairwise (Disjoint on C))
    (hCap:((criticalIter d a)^[t])⁻¹'(J '' G.K 0)⊆J '' G.K k)
    (hConj:∀z∈G.K k,J ((criticalIter d c)^[towerPeriod base T.q (j+1)*t] z)=(criticalIter d a)^[t] (J z)):
    Nonempty (FineTimePalette (a:=a) hd time J C k t):=by
  classical
  let B:Fin p→Set ℂ:=fun i=>J '' C i
  let g:=criticalIter d a
  let F:ℂ→ℂ:=(criticalIter d c)^[towerPeriod base T.q (j+1)*t]
  have hBc(i:Fin p):IsCompact (B i):=(hCc i).image J.continuous
  have hBconn(i:Fin p):IsPreconnected (B i):=(hCconn i).image _ J.continuous.continuousOn
  have hBf(i:Fin p):IsPreconnected (B i)ᶜ:=by
    rw [show (B i)ᶜ=J '' (C i)ᶜ from (J.image_compl _).symm]
    exact (hCf i).image _ J.continuous.continuousOn
  have hBn(i:Fin p):(B i).Nontrivial:=(hCn i).image J.injective
  have hBd:∀i j,i≠j→Disjoint (B i) (B j):=by
    intro i j hij
    refine disjoint_left.2 ?_
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
    exact disjoint_left.1 (hCd hij) hx (J.injective he ▸ hy)
  choose b hb using fun i=>(hBn i).nonempty
  obtain ⟨m,L,index,z,hComp,hGeo,hDis,hUnion⟩:=actual_fine_island_family hd a t B b hBc hBconn hBf hBn hb hBd
  have hSurj:Surjective index:=by
    intro i
    obtain ⟨v,hv⟩:=((criticalIter_surjective d (by omega) a).iterate t) (b i)
    have hV:v∈(g^[t])⁻¹'(⋃j,B j):=by rw [mem_preimage,hv];exact mem_iUnion.mpr ⟨i,hb i⟩
    obtain ⟨l,hl⟩:=mem_iUnion.mp (hUnion.symm ▸ hV)
    refine ⟨l,?_⟩
    by_contra hne
    have hCc:v∈connectedComponentIn ((g^[t])⁻¹'B (index l)) (z l):=by
      rw [←(hComp l).2]
      exact hl
    have hPre:v∈(g^[t])⁻¹'B (index l):=connectedComponentIn_subset _ _ hCc
    have hBv:(g^[t]) v∈B (index l):=hPre
    change (g^[t]) v=b i at hv
    rw [hv] at hBv
    exact disjoint_left.mp (hBd (index l) i hne) hBv (hb i)
  have hm:p≤m:=by simpa using Fintype.card_le_of_surjective index hSurj
  let D:Fin m→Set ℂ:=fun l=>J.symm '' L l
  have hImage(l:Fin m):J '' D l=L l:=by
    rw [show D l=J.symm '' L l from rfl,image_image]
    simp only [Homeomorph.apply_symm_apply,image_id']
  have hSub(l:Fin m):D l⊆G.K k:=by
    rintro _ ⟨w,hw,rfl⟩
    have hW:w∈(g^[t])⁻¹'(J '' G.K 0):=
      preimage_mono (image_mono (hC (index l))) ((connectedComponentIn_subset _ _) ((hComp l).2 ▸ hw))
    obtain ⟨v,hv,he⟩:=hCap hW
    rw [←he,J.symm_apply_apply]
    exact hv
  have hMap(l:Fin m):MapsTo F (D l) (C (index l)):=by
    intro v hv
    have hL:J v∈L l:=by
      rw [←hImage l]
      exact mem_image_of_mem J hv
    have hCc:J v∈connectedComponentIn ((g^[t])⁻¹'B (index l)) (z l):=by
      rw [←(hComp l).2]
      exact hL
    have hPre:J v∈(g^[t])⁻¹'B (index l):=connectedComponentIn_subset _ _ hCc
    have hM:(g^[t]) (J v)∈B (index l):=hPre
    obtain ⟨u,hu,he⟩:=hM
    rw [←hConj _ (hSub l hv)] at he
    have hEq : u = F v := J.injective he
    exact hEq ▸ hu
  have hPhys:(⋃l,D l)=G.K k∩F⁻¹'(⋃i,C i):=by
    ext v;constructor
    · intro hv
      obtain ⟨l,hl⟩:=mem_iUnion.mp hv
      exact ⟨hSub l hl,mem_iUnion.mpr ⟨index l,hMap l hl⟩⟩
    · rintro ⟨hv,hM⟩
      obtain ⟨i,hi⟩:=mem_iUnion.mp hM
      have hJ:J v∈(g^[t])⁻¹'(⋃i,B i):=mem_iUnion.mpr ⟨i,⟨F v,hi,hConj v hv⟩⟩
      obtain ⟨l,hl⟩:=mem_iUnion.mp (hUnion.symm ▸ hJ)
      exact mem_iUnion.mpr ⟨l,⟨J v,hl,J.symm_apply_apply _⟩⟩
  refine ⟨⟨m,hp.trans hm,index,D,L,z,hComp,hImage,fun l=>(hGeo l).1.image J.symm.continuous,
    fun l=>(hGeo l).2.1.image _ J.symm.continuous.continuousOn,?_,fun l=>(hGeo l).2.2.2.image J.symm.injective,
    ?_,hSub,hMap,hUnion,hPhys,?_⟩⟩
  · intro l
    change IsPreconnected (J.symm '' L l)ᶜ
    rw [←J.symm.image_compl]
    exact (hGeo l).2.2.1.image _ J.symm.continuous.continuousOn
  · intro l l' hne
    refine disjoint_left.2 ?_
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
    exact disjoint_left.1 (hDis l l' hne) hx (J.symm.injective he ▸ hy)
  · rw [←hPhys,image_iUnion]

end GeneralMultibrot.ActualALMeasuredSelection
