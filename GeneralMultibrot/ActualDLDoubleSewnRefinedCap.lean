/-
A genuine second sewn surface over the earlier *complete*
physical compact preimages. A finite closed partition is used
to select all and only refined holes within the chosen old K.
The physical compact mark B is already named; its own filled
cap is not independently changed. No degree assumption for
the large lagged source. Source only, kernel recheck pending.
-/
module
public import GeneralMultibrot.ActualDLDoubleSewnEmbedding
public import GeneralMultibrot.ActualDLSewnFineIslandFamily
public import GeneralMultibrot.CanonicalActualFineIslandFamily
@[expose] public section
noncomputable section
open Set Function Filter Topology Complex Metric Bornology
open GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.AnnularCollarCover
open GeneralMultibrot.BoundedCoverWidth (verticalStrip)
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualDLSewnFineIslandFamily
open GeneralMultibrot.ActualDLDoubleSewnEmbedding
namespace GeneralMultibrot.ActualDLDoubleSewnEmbedding
set_option autoImplicit false
set_option maxHeartbeats 3000000

/-- Preconnected subsets of a finite disjoint compact partition
cannot visit two different members. The other members form a
finite closed set, so no local-connectivity assumption. -/
theorem actual_finite_closed_partition_member {p:ℕ}{K:Fin p→Set ℂ}
    (hK:∀i,IsCompact (K i))(hDis:Pairwise fun i j=>Disjoint (K i) (K j))
    {S:Set ℂ}(hSc:IsPreconnected S)(hSU:S⊆⋃i,K i){i:Fin p}(hMeet:(S∩K i).Nonempty):
    S⊆K i:=by
  classical
  let U:=⋃j∈(Finset.univ.erase i),K j
  have hUc:IsClosed U:=((Finset.univ.erase i).isCompact_biUnion (fun j _=>hK j)).isClosed
  have hDisU:Disjoint (K i) U:=by
    rw [disjoint_left]
    intro z hz h
    obtain ⟨j,hj⟩:=mem_iUnion.1 h
    obtain ⟨hjN,hzj⟩:=mem_iUnion.1 hj
    exact disjoint_left.1 (hDis (Ne.symm (Finset.mem_erase.1 hjN).1)) hz hzj
  have hCover:S⊆K i∪U:=by
    intro z hz
    obtain ⟨j,hj⟩:=mem_iUnion.1 (hSU hz)
    by_cases he:j=i
    · exact Or.inl (he ▸ hj)
    · exact Or.inr (mem_iUnion.2 ⟨j,mem_iUnion.2 ⟨Finset.mem_erase.2 ⟨he,Finset.mem_univ _⟩,hj⟩⟩)
  intro z hz
  by_contra hn
  have hzU:z∈U:=(hCover hz).resolve_left hn
  obtain ⟨t,ht,hti,htU⟩:=isPreconnected_closed_iff.1 hSc (K i) U (hK i).isClosed hUc
    hCover hMeet ⟨z,hz,hzU⟩
  exact disjoint_left.1 hDisU hti htU

/-- Construct the filled second sewn cap on the chosen lagged
source using every genuine refined hole it contains. -/
theorem actual_double_sewn_refined_cap {p m:ℕ}{V L B:Set ℂ}{K:Fin p→Set ℂ}{i:Fin p}
    (R:FilledEnd (V\⋃j,K j) (K i))(Q:Fin m→Set ℂ)
    (hK:∀j,IsCompact (K j))(hKd:Pairwise fun j l=>Disjoint (K j) (K l))
    (hL:L=⋃j,Q j)(hLK:L⊆⋃j,K j)
    (hQ:∀j,IsCompact (Q j)∧IsPreconnected (Q j)∧IsPreconnected (Q j)ᶜ∧(Q j).Nontrivial)
    (hQd:Pairwise fun j l=>Disjoint (Q j) (Q l))
    {j₀:Fin m}(hB:B=Q j₀)(hBK:B⊆K i):
    Nonempty (FilledEnd (R.D\R.H ''(K i∩L)) (R.H ''B)):=by
  classical
  let κ:={j:Fin m // (Q j∩K i).Nonempty}
  have hQK(j:κ):Q j.val⊆K i:=actual_finite_closed_partition_member hK hKd
    (hQ j.val).2.1 (fun z hz=>hLK (hL.symm ▸ mem_iUnion.2 ⟨j.val,hz⟩)) j.2
  let A:κ→Set ℂ:=fun j=>R.H ''Q j.val
  have hU: (⋃j,A j)=R.H ''(K i∩L):=by
    ext z
    constructor
    · intro hz
      obtain ⟨j,⟨x,hx,rfl⟩⟩:=mem_iUnion.1 hz
      exact mem_image_of_mem _ ⟨hQK j hx,hL.symm ▸ mem_iUnion.2 ⟨j.val,hx⟩⟩
    · rintro ⟨x,⟨hxK,hxL⟩,rfl⟩
      obtain ⟨j,hj⟩:=mem_iUnion.1 (hL ▸ hxL)
      exact mem_iUnion.2 ⟨⟨j,x,hj,hxK⟩,mem_image_of_mem _ hj⟩
  have hAD(j:κ):A j⊆R.D:=(image_mono ((hQK j).trans R.KV)).trans R.HV
  have hAc(j:κ):IsCompact (A j):=(hQ j.val).1.image R.H.continuous
  have hAconn(j:κ):IsPreconnected (A j):=(hQ j.val).2.1.image _ R.H.continuous.continuousOn
  have hAf(j:κ):IsPreconnected (A j)ᶜ:=by
    change IsPreconnected (R.H ''Q j.val)ᶜ
    rw [←R.H.image_compl]
    exact (hQ j.val).2.2.1.image _ R.H.continuous.continuousOn
  have hAn(j:κ):(A j).Nontrivial:=(hQ j.val).2.2.2.image R.H.injective
  have hAd:Pairwise fun j l=>Disjoint (A j) (A l):=by
    intro j l hne
    rw [disjoint_left]
    rintro z ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
    have he':y=x:=R.H.injective he
    exact disjoint_left.1 (hQd (fun h=>hne (Subtype.ext h))) hx (he' ▸ hy)
  have hUcap:(⋃j,A j)⊆R.C:=by rw [hU,←R.HC];exact image_mono inter_subset_left
  let u:ℂ:=(R.h/2:ℝ)
  have hu:u∈verticalStrip R.h:=by simp [u,verticalStrip,R.U.af.h_pos,half_pos R.U.af.h_pos,half_lt_self R.U.af.h_pos]
  have huD:=R.Jbij.mapsTo (annularExp_maps hu)
  have hY:(R.D\⋃j,A j).Nonempty:=⟨R.J (annularExp u),huD.1,fun h=>huD.2 (hUcap h)⟩
  have hj₀: (Q j₀∩K i).Nonempty:=by
    obtain ⟨x,hx⟩:B.Nonempty:=hB.symm ▸ (hQ j₀).2.2.2.nonempty
    exact ⟨x,hB ▸ hx,hBK hx⟩
  let j:κ:=⟨j₀,hj₀⟩
  have hA0:A j=R.H ''B:=by simp [A,j,hB]
  have h:=actual_filled_finite_hole_end R.Dopen R.Dbounded
    R.Dsimply.isPathConnected.isConnected.isPreconnected A hAc hAconn hAf hAn hAD hAd hY j
  rw [hU,hA0] at h
  exact h

/-- A named genuine inverse component of a refined flower is
one member of the *complete* global inverse-component family.
No new independent choice of the physical B. -/
theorem actual_named_refined_component_in_family {d t p m:ℕ}{c:ℂ}
    (Q:Fin m→Set ℂ)(B:Fin p→Set ℂ)(a:Fin m→Fin p)(v:Fin m→ℂ)
    (hBd:Pairwise fun i j=>Disjoint (B i) (B j))
    (hQ:∀j,((criticalIter d c)^[t]) (v j)∈B (a j)∧
      Q j=connectedComponentIn (((criticalIter d c)^[t])⁻¹'B (a j)) (v j))
    (hAll:(⋃j,Q j)=((criticalIter d c)^[t])⁻¹'(⋃k,B k))
    {i:Fin p}{x:ℂ}(hx:((criticalIter d c)^[t]) x∈B i):
    ∃j,Q j=connectedComponentIn (((criticalIter d c)^[t])⁻¹'B i) x:=by
  let f:=((criticalIter d c)^[t])
  have hxU:x∈⋃j,Q j:=hAll.symm ▸ (show x∈f⁻¹'(⋃k,B k) from mem_iUnion.2 ⟨i,hx⟩)
  obtain ⟨j,hj⟩:=mem_iUnion.1 hxU
  have hxj:x∈connectedComponentIn (f⁻¹'B (a j)) (v j):=(hQ j).2 ▸ hj
  have ha:a j=i:=by
    by_contra hn
    exact disjoint_left.1 (hBd hn) (show x ∈ f ⁻¹' B (a j) from connectedComponentIn_subset _ _ hxj) hx
  refine ⟨j,?_⟩
  exact (hQ j).2.trans (ha ▸ connectedComponentIn_eq hxj)

/-- Actual second cap and entire univalent embedding from the
complete physical refined inverse palette, with the originally
chosen first-lag and earlier-original caps fixed. -/
theorem actual_double_sewn_refined_physical_context {d t p m:ℕ}(hd:2≤d)(c:ℂ)
    {V:Set ℂ}{K:Fin p→Set ℂ}{i:Fin p}(Q:Fin m→Set ℂ)
    (hV:IsOpen V)(hVs:IsSimplyConnected V)(hVb:IsBounded V)
    (hK:∀j,IsCompact (K j))(hKc:∀j,IsPreconnected (K j))(hKf:∀j,IsPreconnected (K j)ᶜ)
    (hKn:∀j,(K j).Nontrivial)(hKV:∀j,K j⊆V)(hDis:Pairwise fun j l=>Disjoint (K j) (K l))
    (hQ:∀j,IsCompact (Q j))(hQc:∀j,IsPreconnected (Q j))(hQf:∀j,IsPreconnected (Q j)ᶜ)
    (hQn:∀j,(Q j).Nontrivial)(hQd:Pairwise fun j l=>Disjoint (Q j) (Q l))
    {L:Set ℂ}(hL:L=((criticalIter d c)^[t])⁻¹'(⋃j,Q j))
    (hLK:L⊆⋃j,K j)(hMeet:∀j,(K j∩L).Nonempty)
    {k:Fin m}{x:ℂ}{B:Set ℂ}(hx:((criticalIter d c)^[t]) x∈Q k)
    (hB:B=connectedComponentIn (((criticalIter d c)^[t])⁻¹'Q k) x)(hBK:B⊆K i)
    (R:FilledEnd (V\⋃j,K j) (K i))(A:FilledEnd (V\L) B):
    ∃C:FilledEnd (R.D\R.H ''(K i∩L)) (R.H ''B),Nonempty (DoubleEmbedding i R C A):=by
  classical
  choose b hb using fun j=>(hQn j).nonempty
  obtain ⟨n,W,a,z,hW,hWg,hWd,hWU⟩:=actual_fine_island_family hd c t Q b hQ hQc hQf hQn hb
    (fun _ _ h=>hQd h)
  obtain ⟨j,hj⟩:=actual_named_refined_component_in_family W Q a z hQd hW hWU hx
  have hLU:L=⋃j,W j:=hL.trans hWU.symm
  have hBc:B=W j:=hB.trans hj.symm
  obtain ⟨C⟩:=actual_double_sewn_refined_cap R W hK hDis hLU hLK hWg (fun _ _ h=>hWd _ _ h) hBc hBK
  have hBL:B⊆L:=by rw [hBc,hLU];exact subset_iUnion W j
  exact ⟨C,actual_double_sewn_embedding i hV hVs hVb (hLU.symm ▸ isCompact_iUnion fun j=>(hWg j).1)
    hLK hK hKc hKf hKn hKV hDis hMeet (subset_inter hBK hBL) R C A⟩

end GeneralMultibrot.ActualDLDoubleSewnEmbedding
