/- Canonical low funnel disks have genuine all-real differentiable
frontier parametrizations, and a second strictly larger low level
contains the original entire closure without mixing any marked
phase. These are literal same-diagram physical contours. -/
module
public import GeneralMultibrot.ActualPrimitiveClosedMarkedTower
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.PrimitiveActualCycleDiagram GeneralMultibrot.PrimitivePhysicalCyclicScale
open GeneralMultibrot.PrimitiveActualMarkedTower GeneralMultibrot.PrimitiveActualMarkedCover
open GeneralMultibrot.ActualPrimitiveFixedHeightCollar GeneralMultibrot.ActualPrimitiveClosedMarkedTower
namespace GeneralMultibrot.ActualPrimitiveCanonicalContours
set_option maxHeartbeats 2600000

theorem actual_low_circle_real_param {ι:Type}{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    (H:Sys Y N P h)(i:ι){y:ℝ}(hy:0<y)(hyh:y<h i):
    let C:ℝ→ℂ:=fun t=>P i ((t:ℂ)+(y:ℂ)*I)
    (∀t,DifferentiableAt ℝ C t)∧∀t,C t∈C '' Icc 0 1:=by
  intro C
  have hz(t:ℝ):((t:ℂ)+(y:ℂ)*I)∈S (h i):=by simp [S,hy,hyh]
  refine ⟨?_,?_⟩
  · intro t
    have hD: DifferentiableAt ℝ (fun t:ℝ=>(t:ℂ)+(y:ℂ)*I) t:=by fun_prop
    have hA: DifferentiableAt ℂ (P i) ((t:ℂ)+(y:ℂ)*I):=
      (H.af i).diff.differentiableAt ((isOpen_S _).mem_nhds (hz t))
    exact (hA.restrictScalars ℝ).comp t hD
  · intro t
    let j:ℤ:=⌊t⌋
    let b:ℝ:=t-(j:ℝ)
    have hb:b∈Icc (0:ℝ) 1:=⟨sub_nonneg.2 (Int.floor_le _),(Int.fract_lt_one _).le⟩
    refine ⟨b,hb,?_⟩
    change P i ((b:ℂ)+(y:ℂ)*I)=P i ((t:ℂ)+(y:ℂ)*I)
    have he:((t:ℂ)+(y:ℂ)*I)=((b:ℂ)+(y:ℂ)*I)+(j:ℂ):=by dsimp [b];push_cast;ring
    rw [he,(H.af i).per (hz b)]

/-- Two genuinely marked nested choices below the same half-funnel.
The outer neighborhoods are not independently chosen approximations. -/
theorem actual_low_marked_double_tower {d p:ℕ}[NeZero p]{c:ℂ}{O:Set ℂ}{K:Fin p→Set ℂ}
    (M:PolynomialPhaseNeighborhoods d p c O K)(L:PhysicalHoles O K)
    (hOb:IsBounded O)(hOs:IsSimplyConnected O)(hConn:∀i,IsPreconnected (K i))
    {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}
    (H:Sys (physicalDomain O K) (physicalF O K) P h)
    {φ θ:Fin p→ℂ→ℂ}(E:∀i,ExteriorPair (K i) (φ i) (θ i))
    (A:∀i,UniversalEnd (physicalDomain O K) (𝓝ˢ (K i)) (θ i) (P (some i)) (h (some i)))
    (y:Fin p→ℝ)(hy:∀i,0<y i∧y i<h (some i)/2):
    ∃ T T':Marked d p c,∃ O₁:Outer T,∃ O₂:Outer T',
      O₁.U=O∧O₂.U=O∧(∀i:ZMod p,T.K i=K (phase i)∧T'.K i=K (phase i))∧
      (∀i:ZMod p,TauCeti.IsJordanDomain (T.B i)∧
        T.B i=T.K i∪P (some (phase i)) '' S (y (phase i))∧
        frontier (T.B i)=(fun t:ℝ=>P (some (phase i)) ((t:ℂ)+(y (phase i):ℂ)*I)) '' Icc 0 1)∧
      (∀i,closure (T.B i)⊆T'.B i)∧
      (∀i,closure (T.B i)⊆O)∧Pairwise (Disjoint on fun i=>closure (T.B i)):=by
  let y':Fin p→ℝ:=fun i=>(y i+h (some i)/2)/2
  have hy'(i:Fin p):0<y' i∧y' i<h (some i)/2:=by dsimp [y'];constructor <;> linarith [(hy i).1,(hy i).2]
  have hyy(i:Fin p):y i<y' i:=by dsimp [y'];linarith [(hy i).2]
  obtain ⟨T,O₁,hO₁,hT,hTcl,hTsep,hTCol⟩:=actual_closed_low_marked_tower M L hOb hOs hConn H E A y hy
  obtain ⟨T',O₂,hO₂,hT',hT'cl,hT'sep,hT'Col⟩:=actual_closed_low_marked_tower M L hOb hOs hConn H E A y' hy'
  refine ⟨T,T',O₁,O₂,hO₁,hO₂,fun i=>⟨(hT i).1,(hT' i).1⟩,fun i=>(hT i).2,?_,fun i=>(hTcl i).2,hTsep⟩
  intro i
  rw [closure_eq_self_union_frontier,(hT i).2.2.2,(hT i).2.2.1,(hT i).1,
      (hT' i).2.2.1,(hT' i).1]
  apply union_subset
  · exact union_subset subset_union_left ((image_mono (S_mono (hyy (phase i)).le)).trans subset_union_right)
  · rintro _ ⟨t,ht,rfl⟩
    exact Or.inr ⟨(t:ℂ)+(y (phase i):ℂ)*I,by simp [S,(hy (phase i)).1,hyy (phase i)],rfl⟩

end GeneralMultibrot.ActualPrimitiveCanonicalContours
