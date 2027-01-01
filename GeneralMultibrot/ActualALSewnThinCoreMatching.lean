/- Recovery reconstruction. Each actual compact inverse core is in
its unique full physical open disk, and each complete thin closed disk
is confined to the SAME prescribed buffer of that core.
No global physical projection injectivity or arbitrary labeling. -/
module
public import GeneralMultibrot.ActualALSewnPhysicalDiskFamily
public import GeneralMultibrot.ActualALSewnSimultaneousMarks
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
open scoped Classical
open GeneralMultibrot GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.ActualALSewnRegularCover GeneralMultibrot.ActualALSewnDiscreteBase
open GeneralMultibrot.ActualALSewnSimultaneousMarks GeneralMultibrot.ActualALSewnPhysicalDiskLabels
open GeneralMultibrot.ActualALSewnPhysicalDiskFamily GeneralMultibrot.ActualALProperThinComponents
open GeneralMultibrot.PolynomialCovering
namespace GeneralMultibrot.ActualALSewnThinCoreMatching
set_option maxHeartbeats 3300000
variable {d t e p τ:ℕ}[NeZero p]{c:ℂ}{Y Y' K K':Set ℂ}
variable {A:FilledEnd Y K}{B:FilledEnd Y' K'}
variable {R:MarkedReturn A B ((criticalIter d c)^[t]) e}(D:RegularData R)(w:target R)
variable (M:LocalMarks (p:=p) (τ:=τ) D w)

theorem actual_thin_core_matching (hd:2≤d)(hJ:∀i,TauCeti.IsJordanDomain (M.V i))
    (hJV:∀i,closure (M.V i)⊆B.D)
    (hReg:∀i,∀z∈A.D,R.G z∈frontier (M.V i)→deriv R.G z≠0)
    (hVDis:Pairwise (Disjoint on fun i=>closure (M.V i)))
    {Q:ZMod p→Set ℂ}(C:∀i,IslandData (τ:=τ) D (Q i))
    (hConn:∀i j,IsPreconnected ((C i).C j))
    (hOnto:∀i j,R.G '' (C i).C j=Q i)
    (hQn:∀i,(Q i).Nonempty)
    (hx:∀i,(M.x i:target R).val∈Q i)(hQV:∀i,Q i⊆M.V i)
    (W:ZMod p→Set ℂ)(O:∀i,(C i).J→Set ℂ)
    (hVW:∀i,closure (M.V i)⊆W i)
    (hBuf:∀i,∀S:Set ℂ,IsPreconnected S→S.Nonempty→S⊆A.D∩R.G⁻¹'W i→
        ∃j,S⊆O i j∧S∩R.G⁻¹'(Q i)⊆(C i).C j)
    (hPrim:∀i,(sheetAt D w M i (M.primary i):ℂ)∈(C i).C (C i).primary):
    ∃G:Core D C≃Disk D w M,
      (∀j,ov D w M (G j)=j.1)∧
      (∀j,(C j.1).C j.2⊆openDisk D w M (G j))∧
      (∀j,closedDisk D w M (G j)⊆O j.1 j.2)∧
      ∀i,G ⟨i,(C i).primary⟩=dk D w M i (M.primary i):=by
  let Rel (k:Core D C)(I:Disk D w M):Prop:=
    ov D w M I=k.1∧(C k.1).C k.2⊆openDisk D w M I
  have hCn(i:ZMod p)(j:(C i).J):((C i).C j).Nonempty:=by
    obtain ⟨q,hq⟩:=hQn i
    obtain ⟨z,hz,_⟩:=show q∈R.G '' (C i).C j from (hOnto i j).symm ▸ hq
    exact ⟨z,hz⟩
  have hCR(i:ZMod p)(j:(C i).J):(C i).C j⊆region A.D (M.V i) R.G:=by
    intro z hz
    exact ⟨(C i).sub j hz,hQV i ((hOnto i j) ▸ mem_image_of_mem _ hz)⟩
  have hCoreMap(k:Core D C):MapsTo R.G ((C k.1).C k.2) (Q k.1):=fun z hz=>(hOnto k.1 k.2) ▸ mem_image_of_mem _ hz
  have hSub(k:Core D C)(I:Disk D w M)(hI:ov D w M I=k.1){z:ℂ}
      (hz: z∈(C k.1).C k.2)(hzI:z∈openDisk D w M I):Rel k I:=by
    refine ⟨hI,?_⟩
    unfold openDisk at hzI⊢
    rw[connectedComponentIn_eq hzI]
    exact (hConn k.1 k.2).subset_connectedComponentIn hz (hI.symm ▸ hCR k.1 k.2)
  have hExist(k:Core D C):∃I,Rel k I:=by
    obtain ⟨z,hz⟩:=hCn k.1 k.2
    have hzR:=hCR k.1 k.2 hz
    rw[actual_whole_open_inverse D w M hJ hJV k.1] at hzR
    obtain ⟨I,hI⟩:=mem_iUnion.1 hzR
    exact ⟨I.val,hSub k I.val I.property hz hI⟩
  choose f hf using hExist
  have hUnique(k:Core D C)(I J:Disk D w M)(hI:Rel k I)(hJ':Rel k J):I=J:=by
    by_contra hn
    obtain ⟨z,hz⟩:=hCn k.1 k.2
    exact disjoint_left.1 (actual_disjoint_closed_disks D w M hd hJ hJV hReg hVDis hn)
      (subset_closure (hI.2 hz)) (subset_closure (hJ'.2 hz))
  have hDiskBuf(I:Disk D w M):∃j:(C (ov D w M I)).J,
      closedDisk D w M I⊆O (ov D w M I) j∧
      closedDisk D w M I∩R.G⁻¹'Q (ov D w M I)⊆(C (ov D w M I)).C j:=by
    let i:=ov D w M I
    have hGeo:=actual_disk_physical_geometry D w M hd hJ hJV hReg I
    have hRegSub:closedDisk D w M I⊆region A.D (closure (M.V i)) R.G:=
      fun z hz=>(actual_whole_closed_inverse D w M hd hJ hJV hReg i).symm ▸
        mem_iUnion.2 ⟨⟨I,rfl⟩,hz⟩
    exact hBuf i _ hGeo.2.1 hGeo.2.2.2.1.nonempty
      (hRegSub.trans (inter_subset_inter_right _ (preimage_mono (hVW i))))
  have hSame(k:Core D C)(j:(C k.1).J)(I:Disk D w M)
      (hI:Rel k I)(hJ':closedDisk D w M I∩R.G⁻¹'Q k.1⊆(C k.1).C j):k.2=j:=by
    by_contra hn
    obtain ⟨z,hz⟩:=hCn k.1 k.2
    exact disjoint_left.1 ((C k.1).disj hn) hz (hJ' ⟨subset_closure (hI.2 hz),hCoreMap k hz⟩)
  have hInject:Injective f:=by
    rintro ⟨i,j⟩ ⟨i',j'⟩ he
    have hi:i=i':=(hf ⟨i,j⟩).1.symm.trans ((congrArg (ov D w M) he).trans (hf ⟨i',j'⟩).1)
    subst i'
    obtain ⟨k,hO₀,hk⟩:=hDiskBuf (f ⟨i,j⟩)
    have hLab:ov D w M (f ⟨i,j⟩)=i:=(hf ⟨i,j⟩).1
    clear hO₀
    revert k hk
    rw[hLab]
    intro k hk
    have h1:=hSame ⟨i,j⟩ k (f ⟨i,j⟩) (hf ⟨i,j⟩) hk
    have h2:=hSame ⟨i,j'⟩ k (f ⟨i,j⟩) (he.symm ▸ hf ⟨i,j'⟩) hk
    exact Sigma.ext rfl (heq_of_eq (h1.trans h2.symm))
  have hSurj:Surjective f:=by
    intro I
    let i:=ov D w M I
    let a:=diskRep D w M I
    let z:ℂ:=sheetAt D w M i a
    have hz:z∈openDisk D w M I:=mem_connectedComponentIn (actual_mark_in_region D w M i a)
    have hzQ:R.G z∈Q i:=by
      have e : R.G z = ((M.x i):ℂ) := congrArg Subtype.val (actual_sheetAt_proj D w M i a)
      rw [e];exact hx i
    obtain ⟨j,_,hj⟩:=hDiskBuf I
    have hR:=hSub ⟨i,j⟩ I rfl (hj ⟨subset_closure hz,hzQ⟩) hz
    exact ⟨⟨i,j⟩,hUnique ⟨i,j⟩ (f ⟨i,j⟩) I (hf _) hR⟩
  let G:Core D C≃Disk D w M:=Equiv.ofBijective f ⟨hInject,hSurj⟩
  refine ⟨G,fun k=>(hf k).1,fun k=>(hf k).2,?_,?_⟩
  · rintro ⟨i,j⟩
    change closedDisk D w M (f ⟨i,j⟩)⊆O i j
    obtain ⟨k,hO,hK⟩:=hDiskBuf (f ⟨i,j⟩)
    have hLab:ov D w M (f ⟨i,j⟩)=i:=(hf ⟨i,j⟩).1
    revert k hO hK
    rw[hLab]
    intro k hO hK
    have ej : j = k := hSame ⟨i,j⟩ k (f ⟨i,j⟩) (hf _) hK
    subst k; exact hO
  · intro i
    let I:=dk D w M i (M.primary i)
    have hz:(sheetAt D w M i (M.primary i):ℂ)∈openDisk D w M I:=by
      rw[show I=dk D w M i (M.primary i) from rfl,actual_openDisk_dk D w M]
      exact mem_connectedComponentIn (actual_mark_in_region D w M i (M.primary i))
    exact hUnique ⟨i,(C i).primary⟩ _ I (hf _) (hSub _ I rfl (hPrim i) hz)
end GeneralMultibrot.ActualALSewnThinCoreMatching
