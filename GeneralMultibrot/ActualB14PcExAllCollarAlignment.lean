/-  Nonuniform PcEx analytic sewing: two disjoint finite
families of genuine local source/target corrections are first
assembled separately, then composed with ONE actual F.
There is no assumption that F matches entire physical bushes. -/
module
public import GeneralMultibrot.ActualB14PcExPhysicalLocalMatch
public import GeneralMultibrot.ActualAKLSFiniteDisjointQC
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualNormalizedFilledEnd
open GeneralMultibrot.ActualAKLSFiniteDisjointQC
open GeneralMultibrot.ActualAKLSPolynomialQCLift GeneralMultibrot.ActualUniformGRTubingQC
namespace GeneralMultibrot.ActualB14PieceQc
set_option maxHeartbeats 5000000

def PcExCoord {ι:Type*}{r:ℝ}(P:RoundAtlas ι r):Option ι→ℂ≃ₜℂ:= fun
  | none => P.A
  | some i => P.B i
def PcExSupport {ι:Type*}{r:ℝ}(P:RoundAtlas ι r):Option ι→Set ℂ:= fun
  | none => {z|1/r<‖P.A z‖}
  | some i => {z|‖P.B i z‖<r}
def PcExClosedLow {ι:Type*}{r:ℝ}(P:RoundAtlas ι r):Option ι→Set ℂ:= fun
  | none => {z|1≤‖P.A z‖}
  | some i => {z|‖P.B i z‖≤1}

theorem actual_PcEx_support_disjoint {ι:Type*}{r:ℝ}(P:RoundAtlas ι r):
    Pairwise (fun i j=>Disjoint (PcExSupport P i) (PcExSupport P j)):=by
  rintro (_|i) (_|j) h
  · exact False.elim (h rfl)
  · exact disjoint_left.2 (fun z hz hw=>hz.not_ge (P.nest j z hw))
  · exact disjoint_left.2 (fun z hz hw=>hw.not_ge (P.nest i z hz))
  · exact disjoint_left.2 (fun z hz hw=>hw.not_ge (P.sib i j (fun he=>h (congrArg some he)) z hz))

theorem actual_PcEx_low_inside_support {ι:Type*}{r:ℝ}(P:RoundAtlas ι r)(hr:1<r):
    ∀i,PcExClosedLow P i⊆PcExSupport P i:=by
  have hInv:1/r<1:=by simpa using one_div_lt_one_div_of_lt zero_lt_one hr
  rintro (_|i)
  · exact fun z hz=>hInv.trans_le hz
  · exact fun z hz=>hz.trans_lt hr

theorem actual_finite_disjoint_QC_option_assembly {ι:Type*}[Fintype ι]
    (U:ι→Set ℂ)(hDis:Pairwise (fun i j=>Disjoint (U i) (U j)))
    (S:ι→ℂ≃ₜℂ)(β:ι→NoWanderingDomains.BeltramiCoeff)
    (hS:∀i,NoWanderingDomains.IsQCAnalytic (S i) (β i))
    (hOut:∀i z,z∉U i→S i z=z):
    ∃J:ℂ≃ₜℂ,∃b:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic J b∧(∀i,EqOn J (S i) (U i))∧
      ∀z,z∉⋃i,U i→J z=z:=by
  classical
  let I:=Fintype.equivFin ι
  obtain ⟨G,b,hG,hEq,hOut'⟩:=actual_finite_disjoint_QC_combination
    (fun i=>U (I.symm i))
    (fun i j hij=>hDis (fun h=>hij (I.symm.injective h)))
    (fun i=>S (I.symm i)) (fun i=>β (I.symm i)) (fun i=>hS _)
    (fun i z hz=>hOut _ z hz)
  let J:=hG.1.1.homeomorph G
  refine ⟨J,b,hG,?_,?_⟩
  · intro i z hz
    have he:=hEq (I i) (by simpa only[I.symm_apply_apply] using hz)
    change G z = S i z
    simpa only[I.symm_apply_apply] using he
  · intro z hz
    exact hOut' z (fun h=>by
      obtain ⟨i,hi⟩:=mem_iUnion.1 h
      exact hz (mem_iUnion.2 ⟨I.symm i,hi⟩))

/-- Exact global equalities on all physical closed low sides.
The maps S,T and their constituent part families are retained
for the relative marked isotopy and twist calibration. -/
theorem actual_PcEx_all_collar_alignment {ι:Type*}[Fintype ι]{r:ℝ}
    (P Q:RoundAtlas ι r)(hr:1<r)(F:ℂ≃ₜℂ){bF:NoWanderingDomains.BeltramiCoeff}
    (hF:NoWanderingDomains.IsQCAnalytic F bF)
    (hP:∀i,∃β:NoWanderingDomains.BeltramiCoeff,NoWanderingDomains.IsQCAnalytic (PcExCoord P i) β)
    (hQ:∀i,∃β:NoWanderingDomains.BeltramiCoeff,NoWanderingDomains.IsQCAnalytic (PcExCoord Q i) β)
    (hMark:∀i,F ((PcExCoord P i).symm 0)=(PcExCoord Q i).symm 0):
    ∃s t:Option ι→ℂ≃ₜℂ,∃S T G:ℂ≃ₜℂ,∃β γ b:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic S β∧NoWanderingDomains.IsQCAnalytic T γ∧NoWanderingDomains.IsQCAnalytic G b∧
      (∀i z,z∉PcExSupport P i→s i z=z)∧(∀i z,z∉PcExSupport Q i→t i z=z)∧
      (∀i:ι,s (some i) ((P.B i).symm 0)=(P.B i).symm 0∧
        t (some i) ((Q.B i).symm 0)=(Q.B i).symm 0)∧
      (∀i,EqOn S (s i) (PcExSupport P i))∧(∀i,EqOn T (t i) (PcExSupport Q i))∧
      (∀z,z∉⋃i,PcExSupport P i→S z=z)∧(∀z,z∉⋃i,PcExSupport Q i→T z=z)∧
      (∀z,G z=T (F (S z)))∧
      (∀i z,z∈PcExClosedLow P i→G z=(PcExCoord Q i).symm (PcExCoord P i z))∧
      (∀i:ι,G ((P.B i).symm 0)=(Q.B i).symm 0):=by
  classical
  choose bP hBP using hP
  choose bQ hBQ using hQ
  have hLocal(i:Option ι):∃s t:ℂ≃ₜℂ,∃β γ:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic s β∧NoWanderingDomains.IsQCAnalytic t γ∧
      (∀z,z∉PcExSupport P i→s z=z)∧(∀z,z∉PcExSupport Q i→t z=z)∧
      (i.isSome→s ((PcExCoord P i).symm 0)=(PcExCoord P i).symm 0∧
        t ((PcExCoord Q i).symm 0)=(PcExCoord Q i).symm 0)∧
      ∀z,z∈PcExClosedLow P i→t (F (s z))=(PcExCoord Q i).symm (PcExCoord P i z):=by
    cases i with
    | none=>
      obtain ⟨s,t,β,γ,hs,ht,hso,hto,hEq⟩:=actual_PcEx_physical_outer_match P.A F Q.A
        (hBP none) hF (hBQ none) (hMark none) hr
      exact ⟨s,t,β,γ,hs,ht,fun z hz=>hso z (le_of_not_gt hz),fun z hz=>hto z (le_of_not_gt hz),by simp,hEq⟩
    | some i=>
      obtain ⟨s,t,β,γ,hs,ht,hs0,ht0,hso,hto,hEq⟩:=actual_PcEx_physical_inner_match (P.B i) F (Q.B i)
        (hBP (some i)) hF (hBQ (some i)) (hMark (some i)) hr
      exact ⟨s,t,β,γ,hs,ht,fun z hz=>hso z (le_of_not_gt hz),fun z hz=>hto z (le_of_not_gt hz),fun _=>⟨hs0,ht0⟩,hEq⟩
  choose s t β₀ γ₀ hs ht hSO hTO hFix hEq using hLocal
  obtain ⟨S,β,hS,hSe,hSout⟩:=actual_finite_disjoint_QC_option_assembly (PcExSupport P)
    (actual_PcEx_support_disjoint P) s β₀ hs hSO
  obtain ⟨T,γ,hT,hTe,hTout⟩:=actual_finite_disjoint_QC_option_assembly (PcExSupport Q)
    (actual_PcEx_support_disjoint Q) t γ₀ ht hTO
  let G:=S.trans (F.trans T)
  obtain ⟨b₁,h₁,_⟩:=actual_qc_comp_bound hF hS
  obtain ⟨b,hG,_⟩:=actual_qc_comp_bound hT h₁
  have hLow:∀i z,z∈PcExClosedLow P i→G z=(PcExCoord Q i).symm (PcExCoord P i z):=by
    intro i z hz
    have hzU:=actual_PcEx_low_inside_support P hr i hz
    have hY:(PcExCoord Q i).symm (PcExCoord P i z)∈PcExClosedLow Q i:=by
      cases i with
      | none=>change 1≤‖Q.A (Q.A.symm (P.A z))‖;rw[Q.A.apply_symm_apply];exact hz
      | some i=>change ‖Q.B i ((Q.B i).symm (P.B i z))‖≤1;rw[(Q.B i).apply_symm_apply];exact hz
    have hYV:=actual_PcEx_low_inside_support Q hr i hY
    have hw:F (s i z)∈PcExSupport Q i:=by
      by_contra h
      apply h
      rw[←hTO i _ h,hEq i z hz]
      exact hYV
    change T (F (S z))=_
    rw[hSe i hzU,hTe i hw,hEq i z hz]
  refine ⟨s,t,S,T,G,β,γ,b,hS,hT,hG,hSO,hTO,
    fun i=>hFix (some i) (by simp),hSe,hTe,hSout,hTout,fun _=>rfl,hLow,?_⟩
  intro i
  have hz:(P.B i).symm 0∈PcExClosedLow P (some i):=by
    change ‖P.B i ((P.B i).symm 0)‖≤1;simp
  rw[hLow _ _ hz]
  change (Q.B i).symm (P.B i ((P.B i).symm 0))=(Q.B i).symm 0
  rw[(P.B i).apply_symm_apply]

end GeneralMultibrot.ActualB14PieceQc
