/- The same actual canonical marked low collars, now for the genuine
near-class corrected compact cycle. Two heights and every phase are
literal in the original Sys. Closed disks lie in the true common host
and are disjoint. No polynomial-only analytic assumption on F. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoMarkedCover
public import GeneralMultibrot.ActualPrimitivePseudoCycleMarkData
public import GeneralMultibrot.ActualPrimitiveFixedHeightCollar
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex Bornology
open GeneralMultibrot GeneralMultibrot.ActualPrimitivePseudoMarkedTower GeneralMultibrot.ActualPrimitivePseudoMarkedCover
open GeneralMultibrot.ActualPrimitivePseudoCycleMarkData GeneralMultibrot.ActualPrimitiveCycleIndex
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.ActualPrimitiveFixedHeightCollar
namespace GeneralMultibrot.ActualPrimitivePseudoCanonicalLowTower
set_option autoImplicit false
set_option maxHeartbeats 3400000

theorem actual_canonical_low_circle_real_param {ι:Type}{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    (H:Sys Y N P h)(i:ι){y:ℝ}(hy:0<y)(hyh:y<h i):
    let C:ℝ→ℂ:=fun t=>P i ((t:ℂ)+(y:ℂ)*I)
    (∀t,DifferentiableAt ℝ C t)∧∀t,C t∈C '' Icc 0 1:=by
  intro C
  have hz(t:ℝ):((t:ℂ)+(y:ℂ)*I)∈S (h i):=by simp[S,hy,hyh]
  refine ⟨?_,?_⟩
  · intro t
    have hD:DifferentiableAt ℝ (fun t:ℝ=>(t:ℂ)+(y:ℂ)*I) t:=by fun_prop
    have hA:DifferentiableAt ℂ (P i) ((t:ℂ)+(y:ℂ)*I):=
      (H.af i).diff.differentiableAt ((isOpen_S _).mem_nhds (hz t))
    exact (hA.restrictScalars ℝ).comp t hD
  · intro t
    let j:ℤ:=⌊t⌋
    let b:ℝ:=t-(j:ℝ)
    have hb:b∈Icc (0:ℝ) 1:=⟨sub_nonneg.2 (Int.floor_le _),(Int.fract_lt_one _).le⟩
    refine ⟨b,hb,?_⟩
    change P i ((b:ℂ)+(y:ℂ)*I)=P i ((t:ℂ)+(y:ℂ)*I)
    have he:((t:ℂ)+(y:ℂ)*I)=((b:ℂ)+(y:ℂ)*I)+(j:ℂ):=by dsimp[b];push_cast;ring
    rw[he,(H.af i).per (hz b)]

theorem actual_pseudo_closed_low_marked_tower {d p:ℕ}[NeZero p]{c:ℂ}{φ:ℂ≃ₜℂ}{A O:Set ℂ}
    (T:CycleData d p c φ A)(hφ0:φ 0=0)
    {β:NoWanderingDomains.BeltramiCoeff}(hQC:NoWanderingDomains.IsQCAnalytic φ β)
    {K:Fin p→Set ℂ}(hK:∀i,K i=((criticalIter d c∘φ)^[i.val]) '' A)
    (L:PhysicalHoles O K)(hOb:IsBounded O)(hOs:IsSimplyConnected O)
    {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}
    (H:Sys (physicalDomain O K) (physicalF O K) P h)
    {ψ θ:Fin p→ℂ→ℂ}(E:∀i,ExteriorPair (K i) (ψ i) (θ i))
    (U:∀i,UniversalEnd (physicalDomain O K) (𝓝ˢ (K i)) (θ i) (P (some i)) (h (some i)))
    (y:Fin p→ℝ)(hy:∀i,0<y i∧y i<h (some i)/2):
    ∃M:PseudoMarked d p c φ,∃Om:Outer M,Om.U=O∧
      (∀i:ZMod p,M.K i=K (phase i)∧TauCeti.IsJordanDomain (M.B i)∧
        M.B i=M.K i∪P (some (phase i)) '' S (y (phase i))∧
        frontier (M.B i)=(fun t:ℝ=>P (some (phase i)) ((t:ℂ)+(y (phase i):ℂ)*I)) '' Icc 0 1)∧
      (∀i,closure (M.B i)⊆O)∧Pairwise (Disjoint on fun i=>closure (M.B i)):=by
  let F:=criticalIter d c∘φ
  have hY(i:Fin p):physicalDomain O K⊆(K i)ᶜ:=fun z hz hki=>hz.2 (mem_iUnion.2 ⟨i,hki⟩)
  have hConn(i:Fin p):IsConnected (K i):=hK i ▸ T.hConn i
  choose B hBJ hBE hBF hBK using fun i=>actual_sys_funnel_at H (some i) (L.compact i) (hConn i).isPreconnected
    (hConn i).nonempty (hY i) (E i) (U i) (hy i).1 (hy i).2
  have hHalf(i:Fin p):closure (B i)⊆K i∪P (some i) '' S (h (some i)/2):=by
    rw[closure_eq_self_union_frontier,hBF i,hBE i]
    apply union_subset
    · exact union_subset subset_union_left ((image_mono (S_mono (hy i).2.le)).trans subset_union_right)
    · rintro _ ⟨t,ht,rfl⟩
      exact Or.inr ⟨(t:ℂ)+(y i:ℂ)*I,by simp[S,(hy i).1,(hy i).2],rfl⟩
  have hMap(i:Fin p):MapsTo (P (some i)) (S (h (some i)/2)) (physicalDomain O K):=
    fun z hz=>(U i).af.maps (S_mono (by linarith[H.pos (some i)]) hz)
  have hClosedSub(i:Fin p):closure (B i)⊆O:=
    (hHalf i).trans (union_subset (L.sub i) (fun z hz=>by rcases hz with ⟨w,hw,rfl⟩;exact (hMap i hw).1))
  have hSep:Pairwise (Disjoint on fun i=>closure (B i)):=by
    intro i j hij
    apply disjoint_left.2
    intro z hz hz'
    rcases hHalf i hz with hz|⟨u,hu,rfl⟩
    · rcases hHalf j hz' with hz'|⟨v,hv,he⟩
      · exact disjoint_left.1 (L.disj i j hij) hz hz'
      · exact hY i (hMap j hv) (he.symm ▸ hz)
    · rcases hHalf j hz' with hz'|⟨v,hv,he⟩
      · exact hY j (hMap i hu) hz'
      · exact hij (Option.some.inj (actual_sys_half_distinct H hu hv he.symm))
  let M:PseudoMarked d p c φ:=
    {φ0:=hφ0
     B:=fun i=>B (phase i)
     K:=fun i=>K (phase i)
     Bopen:=fun i=>(hBJ (phase i)).isOpen
     Bbounded:=fun i=>(hBJ (phase i)).isBounded
     Bfull:=fun i=>bounded_simplyConnected_full (hBJ (phase i)).isOpen (hBJ (phase i)).isSimplyConnected (hBJ (phase i)).isBounded
     Bconn:=fun i=>(hBJ (phase i)).isConnected.isPreconnected
     Bdisj:=fun i j hij=>(hSep ((ZMod.finEquiv p).symm.injective.ne hij)).mono subset_closure subset_closure
     Kconn:=fun i=>hConn (phase i)
     Ksub:=fun i=>hBK (phase i)
     Kmap:=fun i z hz=>by
       have he:F ''K (phase i)=K (next (phase i)):=by
         rw[hK (phase i),hK (next (phase i))]
         exact T.map _
       change F z∈K (phase (i+1))
       rw[←next_phase,←he];exact mem_image_of_mem F hz
     zero:=by
       rw[hK (phase (0:ZMod p)),phase_val,ZMod.val_zero,iterate_zero,image_id]
       exact T.zero}
  let Om:Outer M:=⟨β,hQC,O,L.openU,hOb,hOs.isPathConnected.isConnected,
    bounded_simplyConnected_full L.openU hOs hOb,fun i=>subset_closure.trans (hClosedSub (phase i))⟩
  exact ⟨M,Om,rfl,fun i=>⟨rfl,hBJ (phase i),hBE (phase i),hBF (phase i)⟩,
    fun i=>hClosedSub _,fun i j hij=>hSep ((ZMod.finEquiv p).symm.injective.ne hij)⟩
end GeneralMultibrot.ActualPrimitivePseudoCanonicalLowTower
