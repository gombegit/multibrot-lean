/- Actual same-Sys nested positive contours exhaust the genuine
corrected compact phases at all infinitely many fine heights. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoCanonicalLowTower
public import GeneralMultibrot.ActualPrimitivePseudoOriginalCoreComponents
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot
open GeneralMultibrot.ActualPrimitivePseudoMarkedTower GeneralMultibrot.ActualPrimitivePseudoMarkedCover
open GeneralMultibrot.ActualPrimitivePseudoCycleMarkData GeneralMultibrot.ActualPrimitiveCycleIndex
open GeneralMultibrot.ActualPrimitivePseudoCanonicalLowTower GeneralMultibrot.ActualPrimitivePseudoOriginalCoreComponents
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalQuadCore
namespace GeneralMultibrot.ActualPrimitivePseudoRefiningContours
set_option autoImplicit false
set_option maxHeartbeats 3500000
theorem actual_pseudo_refining_all_marked_contours {d p:ℕ}[NeZero p]{c:ℂ}{φ:ℂ≃ₜℂ}{C O:Set ℂ}{K:Fin p→Set ℂ}
    (M:CycleData d p c φ C)(hφ0:φ 0=0)
    {β:NoWanderingDomains.BeltramiCoeff}(hQC:NoWanderingDomains.IsQCAnalytic φ β)
    (hKM:∀i,K i=((criticalIter d c∘φ)^[i.val]) '' C)
    (L:PhysicalHoles O K)(hOb:IsBounded O)(hOs:IsSimplyConnected O)
    (hFull:∀i,IsPreconnected (K i)ᶜ)(hNon:∀i,(K i).Nontrivial)
    {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}
    (H:Sys (physicalDomain O K) (physicalF O K) P h)
    {ψ θ:Fin p→ℂ→ℂ}(E:∀i,ExteriorPair (K i) (ψ i) (θ i))
    (A:∀i,UniversalEnd (physicalDomain O K) (𝓝ˢ (K i)) (θ i) (P (some i)) (h (some i)))
    (y:Fin p→ℝ)(hy:∀i,0<y i∧y i<h (some i)/2):
    ∃T:ℕ→PseudoMarked d p c φ,∃U:∀m,Outer (T m),(∀m,(U m).U=O)∧RefiningPseudoMarks T∧
      (∀m (i:ZMod p),(T m).K i=K (phase i)∧TauCeti.IsJordanDomain ((T m).B i)∧
        (T m).B i=(T m).K i∪P (some (phase i)) '' S (y (phase i)/((m:ℝ)+1))∧
        frontier ((T m).B i)=(fun t:ℝ=>P (some (phase i)) ((t:ℂ)+((y (phase i)/((m:ℝ)+1)):ℂ)*I)) '' Icc 0 1)∧
      (∀m i,closure ((T m).B i)⊆O)∧∀m,Pairwise (Disjoint on fun i=>closure ((T m).B i)):=by
  let z:ℕ→Fin p→ℝ:=fun m i=>y i/((m:ℝ)+1)
  have hZ(m:ℕ)(i:Fin p):0<z m i∧z m i<h (some i)/2:=by
    refine ⟨div_pos (hy i).1 (by positivity),?_⟩
    have hLe:z m i≤y i:=div_le_self (hy i).1.le (by linarith [show 0≤(m:ℝ) by positivity])
    exact hLe.trans_lt (hy i).2
  choose T U hU hT hTcl hTsep using fun m=>actual_pseudo_closed_low_marked_tower M hφ0 hQC hKM L hOb hOs H E A (z m) (hZ m)
  have hK(m:ℕ)(i:ZMod p):(T m).K i=(T 0).K i:= (hT m i).1.trans (hT 0 i).1.symm
  have hLt(m:ℕ)(i:Fin p):z (m+1) i<z m i:=by
    dsimp [z];push_cast
    exact div_lt_div_of_pos_left (hy i).1 (by positivity) (by linarith)
  have hNest(m:ℕ)(i:ZMod p):closure ((T (m+1)).B i)⊆(T m).B i:=by
    rw [closure_eq_self_union_frontier,(hT (m+1) i).2.2.2,(hT (m+1) i).2.2.1,(hT (m+1) i).1,
      (hT m i).2.2.1,(hT m i).1]
    apply union_subset
    · exact union_subset subset_union_left ((image_mono (S_mono (hLt m _).le)).trans subset_union_right)
    · rintro _ ⟨t,ht,rfl⟩
      exact Or.inr ⟨(t:ℂ)+(z (m+1) (phase i):ℂ)*I,by simp [S,(hZ (m+1) _).1,hLt],rfl⟩
  have hCore(i:ZMod p):(⋂m,closure ((T m).B i))=(T 0).K i:=by
    ext w;constructor
    · intro hw
      by_contra hn
      have hnK:w∉K (phase i):=by rwa [←(hT 0 i).1]
      have hN:({w}:Set ℂ)ᶜ∈physicalF O K (some (phase i)):=
        isClosed_singleton.isOpen_compl.mem_nhdsSet.2 (fun z hz hv=>hnK ((mem_singleton_iff.1 hv) ▸ hz))
      obtain ⟨ε,hε,hLow⟩:=(H.af (some (phase i))).low _ hN
      obtain ⟨m,hm⟩:=exists_nat_gt (y (phase i)/ε)
      have hSmall:z m (phase i)<ε:=by
        dsimp [z]
        apply (div_lt_iff₀ (by positivity :0<(m:ℝ)+1)).2
        have hM: y (phase i)<(m:ℝ)*ε:=(div_lt_iff₀ hε).1 hm
        nlinarith
      have hW:=mem_iInter.1 hw m
      rw [closure_eq_self_union_frontier,(hT m i).2.2.2,(hT m i).2.2.1,(hT m i).1] at hW
      rcases hW with (hKW|⟨t,ht,he⟩)|⟨t,ht,he⟩
      · exact hnK hKW
      · exact (hLow t (S_mono ((hZ m _).2.le.trans (half_le_self (H.pos _).le)) ht) (ht.2.trans hSmall)) (mem_singleton_iff.2 he)
      · let v:ℂ:=(t:ℂ)+(z m (phase i):ℂ)*I
        have hv:v∈S (h (some (phase i))):=by simp [S,v,(hZ m _).1,(hZ m _).2.trans (half_lt_self (H.pos _))]
        exact (hLow v hv (by simpa [v] using hSmall)) (mem_singleton_iff.2 he)
    · intro hw;apply mem_iInter.2;intro m;exact subset_closure ((T m).Ksub i ((hK m i).symm ▸ hw))
  have hR:RefiningPseudoMarks T:=⟨hK,hNest,hCore,fun i=>(hT 0 i).1.symm ▸ L.compact (phase i),
    fun i=>(hT 0 i).1.symm ▸ hFull (phase i),fun i=>(hT 0 i).1.symm ▸ hNon (phase i)⟩
  refine ⟨T,U,hU,hR,?_,hTcl,hTsep⟩
  intro m i
  simpa only [z,Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_natCast,Complex.ofReal_one] using hT m i

end GeneralMultibrot.ActualPrimitivePseudoRefiningContours
