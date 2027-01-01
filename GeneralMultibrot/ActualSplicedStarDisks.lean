/-
Private general-degree Multibrot. A finite actual star/sector
decomposition with the exact upper closure incidence determines
the connected components of the complement of the closed connected
cut obstacle. This elementary topological gluing does not require
local connectedness of the compact holes.
-/
module
public import GeneralMultibrot.ActualExcludedClosedPieces
public import GeneralMultibrot.ActualSectorSimplyConnected

@[expose] public section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.ActualExcludedClosedPieces
noncomputable section
namespace GeneralMultibrot.ActualSplicedStarDisks
set_option maxHeartbeats 1900000

def starDisk {J I:Type*} (Y:Set ℂ) (S:J→Set ℂ) (V:I→Set ℂ) (b:I→J) (x:J):Set ℂ:=
  (Y∩S x)∪⋃i,⋃(_ : b i=x),V i

/-- Exact physical component criterion from finitely many closed old
stars and open cut sectors. Every sector touches the assigned old
center, and its surviving outer boundary meets only that old star.
Then the actual splice pieces are simply connected components. -/
theorem spliced_star_disks_are_components {J I:Type*} [Finite J] [Finite I]
    {E:Set ℂ} (hE:IsClosed E) (hEc:IsConnected E) (hEb:¬IsBounded E)
    (S:J→Set ℂ) (V:I→Set ℂ) (b:I→J) (p:J→ℂ)
    (hS:∀x,IsClosed (S x)) (hSd:Pairwise (fun x y=>Disjoint (S x) (S y)))
    (hSc:∀x,IsPreconnected (Eᶜ∩S x)) (hp:∀x,p x∈Eᶜ∩S x)
    (hV:∀i,IsPreconnected (V i)) (hVS:∀i,V i⊆Eᶜ)
    (hVd:Pairwise (fun i j=>Disjoint (V i) (V j)))
    (hNo:∀i x,Disjoint (V i) (S x))
    (hTouch:∀i,p (b i)∈closure (V i))
    (hCl:∀i,Eᶜ∩closure (V i)⊆V i∪S (b i))
    (hCover:Eᶜ⊆(⋃x,S x)∪⋃i,V i) :
    let D:=starDisk Eᶜ S V b
    (∀x,D x=connectedComponentIn Eᶜ (p x)∧IsSimplyConnected (D x))∧
      Pairwise (fun x y=>Disjoint (D x) (D y))∧(⋃x,D x)=Eᶜ := by
  classical
  dsimp only
  let Y:=Eᶜ
  let D:=starDisk Y S V b
  let C:=fun x:J=>S x∪⋃i,⋃(_ : b i=x),closure (V i)
  have hDsub(x:J):D x⊆Y:=by
    rintro z (hz|hz)
    · exact hz.1
    · obtain ⟨i,_,hi⟩:=mem_iUnion₂.1 hz
      exact hVS i hi
  have hpD(x:J):p x∈D x:=Or.inl (hp x)
  have hDi(x:J):D x=Y∩C x:=by
    ext z
    constructor
    · intro hz
      refine ⟨hDsub x hz,?_⟩
      rcases hz with hz|hz
      · exact Or.inl hz.2
      · obtain ⟨i,he,hi⟩:=mem_iUnion₂.1 hz
        exact Or.inr (mem_iUnion₂.2 ⟨i,he,subset_closure hi⟩)
    · rintro ⟨hz,hC⟩
      rcases hC with hs|hv
      · exact Or.inl ⟨hz,hs⟩
      · obtain ⟨i,he,hi⟩:=mem_iUnion₂.1 hv
        rcases hCl i ⟨hz,hi⟩ with h|h
        · exact Or.inr (mem_iUnion₂.2 ⟨i,he,h⟩)
        · exact Or.inl ⟨hz,he ▸ h⟩
  have hCc(x:J):IsClosed (C x):=(hS x).union (isClosed_iUnion_of_finite fun i=>isClosed_iUnion_of_finite fun (_ : b i=x)=>isClosed_closure)
  have hDd:Pairwise (fun x y=>Disjoint (D x) (D y)):=by
    intro x y hne
    refine disjoint_left.2 ?_
    rintro z (hx|hx) (hy|hy)
    · exact disjoint_left.1 (hSd hne) hx.2 hy.2
    · obtain ⟨i,_,hi⟩:=mem_iUnion₂.1 hy
      exact disjoint_left.1 (hNo i x) hi hx.2
    · obtain ⟨i,_,hi⟩:=mem_iUnion₂.1 hx
      exact disjoint_left.1 (hNo i y) hi hy.2
    · obtain ⟨i,he,hi⟩:=mem_iUnion₂.1 hx
      obtain ⟨j,hf,hj⟩:=mem_iUnion₂.1 hy
      by_cases h:i=j
      · exact hne (he.symm.trans (h.symm ▸ hf))
      · exact disjoint_left.1 (hVd h) hi hj
  have hDU:(⋃x,D x)=Y:=by
    refine subset_antisymm (iUnion_subset hDsub) ?_
    intro z hz
    rcases hCover hz with h|h
    · obtain ⟨x,hx⟩:=mem_iUnion.1 h
      exact mem_iUnion.2 ⟨x,Or.inl ⟨hz,hx⟩⟩
    · obtain ⟨i,hi⟩:=mem_iUnion.1 h
      exact mem_iUnion.2 ⟨b i,Or.inr (mem_iUnion₂.2 ⟨i,rfl,hi⟩)⟩
  have hDcon(x:J):IsPreconnected (D x):=by
    let W:Option I→Set ℂ:=fun i=>match i with
      | none=>Y∩S x
      | some i=>if b i=x then insert (p x) (V i) else {p x}
    have hWp:∀i,p x∈W i:=by
      intro i
      cases i with
      | none=>exact hp x
      | some i=>by_cases he:b i=x <;> simp [W,he]
    have hWc:∀i,IsPreconnected (W i):=by
      intro i
      cases i with
      | none=>exact hSc x
      | some i=>
        by_cases he:b i=x
        · simp only [W,he,if_true]
          apply (hV i).subset_closure (subset_insert _ _)
          rintro z (hz|hz)
          · exact hz.symm ▸ (he ▸ hTouch i)
          · exact subset_closure hz
        · simp [W,he,isPreconnected_singleton]
    have hWUnion:(⋃i,W i)=D x:=by
      ext z
      constructor
      · intro h
        obtain ⟨i,hi⟩:=mem_iUnion.1 h
        cases i with
        | none=>exact Or.inl hi
        | some i=>
          by_cases he:b i=x
          · simp only [W,he,if_true,mem_insert_iff] at hi
            exact hi.elim (fun hz=>hz.symm ▸ hpD x) (fun hz=>Or.inr (mem_iUnion₂.2 ⟨i,he,hz⟩))
          · simp [W,he] at hi
            exact hi.symm ▸ hpD x
      · rintro (hz|hz)
        · exact mem_iUnion.2 ⟨none,hz⟩
        · obtain ⟨i,he,hi⟩:=mem_iUnion₂.1 hz
          exact mem_iUnion.2 ⟨some i,by simp [W,he,hi]⟩
    rw [←hWUnion]
    exact isPreconnected_iUnion ⟨p x,mem_iInter.2 hWp⟩ hWc
  have hDcomp(x:J):D x=connectedComponentIn Y (p x):=by
    have hInc: D x⊆connectedComponentIn Y (p x):=(hDcon x).subset_connectedComponentIn (hpD x) (hDsub x)
    let T:=connectedComponentIn Y (p x)
    let Z:=fun j:J=>(Subtype.val:Y→ℂ) ⁻¹' C j
    let A:Set Y:=Subtype.val ⁻¹' T
    have hAimage:(Subtype.val:Y→ℂ) '' A=T:=by
      ext z;constructor
      · rintro ⟨w,hw,rfl⟩;exact hw
      · intro hz;exact ⟨⟨z,connectedComponentIn_subset _ _ hz⟩,hz,rfl⟩
    have hAc:IsPreconnected A:=IsInducing.subtypeVal.isPreconnected_image.mp (hAimage.symm ▸ isPreconnected_connectedComponentIn)
    have hpT:p x∈T:=mem_connectedComponentIn (hp x).1
    have hAne:A.Nonempty:=⟨⟨p x,(hp x).1⟩,hpT⟩
    have hZd:Pairwise (fun x y=>Disjoint (Z x) (Z y)):=by
      intro i j hne
      refine disjoint_left.2 ?_
      intro z hz hw
      exact disjoint_left.1 (hDd hne) ((hDi i).symm ▸ (show z.1∈Y∩C i from ⟨z.2,hz⟩)) ((hDi j).symm ▸ (show z.1∈Y∩C j from ⟨z.2,hw⟩))
    have hAZ:A⊆⋃j,Z j:=by
      intro z hz
      have hzU:z.1∈⋃j,D j:=by rw [hDU];exact z.2
      obtain ⟨j,hj⟩:=mem_iUnion.1 hzU
      rw [hDi j] at hj
      exact mem_iUnion.2 ⟨j,hj.2⟩
    obtain ⟨j,hj⟩:=finite_disjoint_closed_cover_one (fun j=>(hCc j).preimage continuous_subtype_val) hZd hAc hAne hAZ
    have hjx:j=x:=by
      by_contra he
      have hJ:p x∈D j:=by rw [hDi];exact ⟨(hp x).1,hj (show ⟨p x,(hp x).1⟩∈A from hpT)⟩
      exact disjoint_left.1 (hDd he) hJ (hpD x)
    refine subset_antisymm hInc (fun z hz=>?_ )
    have hz':⟨z,connectedComponentIn_subset _ _ hz⟩∈A:=hz
    rw [hDi]
    exact ⟨connectedComponentIn_subset _ _ hz,hjx ▸ hj hz'⟩
  refine ⟨fun x=>⟨hDcomp x,?_⟩,hDd,hDU⟩
  change IsSimplyConnected (D x)
  rw [hDcomp]
  have hf:IsPreconnected (connectedComponentIn Y (p x))ᶜ:=CutTopology.compl_comp_preconn hE hEc (p x)
  have hb:¬IsBounded (connectedComponentIn Y (p x))ᶜ:=fun he=>hEb (he.subset fun z hz hzC=>connectedComponentIn_subset _ _ hzC hz)
  have hcon:IsConnected (connectedComponentIn Y (p x)):=⟨⟨p x,mem_connectedComponentIn (hp x).1⟩,isPreconnected_connectedComponentIn⟩
  exact TauCeti.isSimplyConnected_of_filledHull_subset hE.isOpen_compl.connectedComponentIn hcon
    (TauCeti.filledHull_eq_self hf hb).le

end GeneralMultibrot.ActualSplicedStarDisks
