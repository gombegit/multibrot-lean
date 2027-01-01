/- Construct the literal based petal mark while retaining its
actual full simply connected bounded reservoir and the exact
inclusion in the prescribed physical region. The same region
will be used for the enlarged critical inverse child, so no
extra sheets or change of marked homotopy class occurs. -/
module
public import GeneralMultibrot.ActualBasedPetalMark
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.UnboundedCuspTheory
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.ActualCircleEnergySeparation GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ActualFineIslandLocalDegree GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.LittleCycleFullness
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 1800000

theorem actual_based_petal_mark_in_reservoir {Q K Y V:Set ℂ}
    (hQ:IsCompact Q)(hQc:IsPreconnected Q)(hQf:IsPreconnected Qᶜ)(hQn:Q.Nontrivial)
    (hK:IsCompact K)(hKc:IsPreconnected K)(hKf:IsPreconnected Kᶜ)(hKn:K.Nontrivial)(hKQ:K⊆Q)
    (hV:IsOpen V)(hQV:Q⊆V)(hFree:V\K⊆Y)
    {p P θ:ℂ→ℂ}{h:ℝ}(hp:Univ Y p)(E:UniversalEnd Y (𝓝ˢ K) θ P h)
    (ha:p 0∈Q\K):
    ∃M:BasedPetalMark Y Q K p P h,IsSimplyConnected M.W∧IsBounded M.W∧M.W⊆V:=by
  obtain ⟨W,hWo,hWc,hWb,hWf,hQW,hWV⟩:=actual_connected_full_neighborhood hQ hQc hQf hQn hV hQV
  have hWs:IsSimplyConnected W:=TauCeti.isSimplyConnected_of_filledHull_subset hWo
    ⟨hQn.nonempty.mono hQW,hWc⟩ (TauCeti.filledHull_eq_self hWf (unbounded_compl_of_bounded hWb)).le
  obtain ⟨A⟩:=actual_ring_coordinates_exists hWo hWs hWb hK hKc hKf hKn (hKQ.trans hQW)
  have hWY:W\K⊆Y:=fun z hz=>hFree ⟨hWV hz.1,hz.2⟩
  obtain ⟨R,L,a,haS,hA,hPin,_⟩:=actual_petal_ring_based_lift A hWY E hp ⟨hQW ha.1,ha.2⟩
  exact ⟨⟨W,hWo,hQW,hWY,A,R,L,a,haS,hA,hPin⟩,hWs,hWb,hWV⟩

theorem actual_calibrate_ring_map_to_based_mark {Y Q K:Set ℂ}{p P:ℂ→ℂ}{h k:ℝ}
    (M:BasedPetalMark Y Q K p P h)
    {B J:ℂ→ℂ}(hJd:DifferentiableOn ℂ J (S k))(hJm:MapsTo J (S k) (S M.A.h))
    (hJper:∀z∈S k,J (z+1)=J z+1)
    (hEq:∀z∈S k,M.A.P (J z)=B z)
    {a:ℂ}(ha:a∈S k)(hAnchor:B a=p 0):
    ∃T:ℂ→ℂ,DifferentiableOn ℂ T (S k)∧MapsTo T (S k) (S h)∧
      (∀z∈S k,P (T z)=B z)∧(∀z∈S k,T (z+1)=T z+1)∧M.L.T' (T a)=0:=by
  have hA:M.A.P (J a)=M.A.P M.a:=(hEq a ha).trans (hAnchor.trans M.pa.symm)
  obtain ⟨n,hn⟩:=M.A.fibers _ (hJm ha) _ M.ma hA
  let S₀:ℂ→ℂ:=fun z=>J z+n
  have hSd:DifferentiableOn ℂ S₀ (S k):=hJd.add_const _
  have hSm:MapsTo S₀ (S k) (S M.A.h):=fun z hz=>CanonicalIdeal.add_mem (hJm hz) n
  refine ⟨M.R.T∘S₀,M.R.d.comp hSd hSm,M.R.m.comp hSm,?_,?_,?_⟩
  · intro z hz
    change P (M.R.T (S₀ z))=B z
    rw[M.R.c _ (hSm hz),id_eq,show S₀ z=J z+n from rfl,M.A.chart.af.per (hJm hz) n,hEq _ hz]
  · intro z hz
    have hS:S₀ (z+1)=S₀ z+1:=by dsimp[S₀];rw[hJper _ hz];ring
    change M.R.T (S₀ (z+1))=M.R.T (S₀ z)+1
    rw[hS,M.R.per _ (hSm hz)]
  · change M.L.T' (M.R.T (J a+n))=0
    rw[←hn,M.pin]

end GeneralMultibrot.ActualNormalizedFilledEnd
