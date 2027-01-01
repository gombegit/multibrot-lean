/- Keep the entire chosen simply connected real petal reservoir:
it must contain the whole physical sheet, not merely a smaller
compact neighborhood of the petal. The marked ring is pinned at
the actual base point, and any ray path approaching its literal
compact hole approaches the lower strip uniformly. -/
module
public import GeneralMultibrot.ActualBasedPetalReservoir
public import GeneralMultibrot.UnboundedMotionLiftCompare
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalStripAutomorphism
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualCircleEnergySeparation
open GeneralMultibrot.CanonicalDeckStrip GeneralMultibrot.UnboundedCuspTheory
open GeneralMultibrot.UnboundedMotionLiftCompare
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2600000

theorem actual_full_reservoir_petal_mark {Y Q K W:Set ℂ}
    (hWo:IsOpen W)(hWs:IsSimplyConnected W)(hWb:IsBounded W)
    (hK:IsCompact K)(hKc:IsPreconnected K)(hKf:IsPreconnected Kᶜ)(hKn:K.Nontrivial)
    (hKQ:K⊆Q)(hQW:Q⊆W)(hWY:W\K⊆Y)
    {p P θ:ℂ→ℂ}{h:ℝ}(hp:Univ Y p)(E:UniversalEnd Y (𝓝ˢ K) θ P h)(ha:p 0∈Q\K):
    ∃M:BasedPetalMark Y Q K p P h,M.W=W:=by
  obtain ⟨A⟩:=actual_ring_coordinates_exists hWo hWs hWb hK hKc hKf hKn (hKQ.trans hQW)
  obtain ⟨R,L,a,haS,hA,hPin,_⟩:=actual_petal_ring_based_lift A hWY E hp ⟨hQW ha.1,ha.2⟩
  exact ⟨⟨W,hWo,hQW,hWY,A,R,L,a,haS,hA,hPin⟩,rfl⟩

theorem actual_ring_lift_low_of_project_to_hole {W K:Set ℂ}(A:RingCoordinates W K)
    {ι:Type*}{f:Filter ι}{u:ι→ℂ}
    (hu:∀ᶠ i in f,u i∈S A.h)
    (hK:∀O∈𝓝ˢ K,∀ᶠ i in f,A.P (u i)∈O):
    ∀ε>0,∀ᶠ i in f,(u i).im<ε:=by
  intro ε hε
  obtain ⟨O,hO,hOnto⟩:=A.chart.onto ε hε
  filter_upwards[hu,hK O hO] with i hi hOi
  have hP:A.P (u i)∈W\K:=A.chart.af.maps hi
  obtain ⟨z,hz,hEq⟩:=hOnto ⟨hOi,hP⟩
  have hzS:z∈S A.h:=S_mono (min_le_right _ _) hz
  obtain ⟨n,hn⟩:=A.fibers _ hi _ hzS hEq.symm
  have hEqim:z.im=(u i).im:=by rw[hn];simp[add_im]
  rw[←hEqim]
  exact hz.2.trans_le (min_le_left _ _)

theorem actual_full_reservoir_sheet_lift {Y Q K:Set ℂ}{p P:ℂ→ℂ}{h:ℝ}
    (M:BasedPetalMark Y Q K p P h)
    {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
    {S₀:Set E}(hS₀:Convex ℝ S₀){g:E→ℂ}
    (hgd:ContinuousOn g S₀)(hgm:MapsTo g S₀ (M.W\K))
    {a:E}(ha:a∈S₀)(hBase:g a=p 0)(hKc:IsClosed K):
    ∃T:E→ℂ,ContinuousOn T S₀∧MapsTo T S₀ (S M.A.h)∧
      (∀z∈S₀,M.A.P (T z)=g z)∧T a=M.a∧
      (∀z∈S₀,p (M.L.T' (M.R.T (T z)))=g z)∧M.L.T' (M.R.T (T a))=0:=by
  let f:=M.A.P ∘ ds M.A.h
  have hf:Univ (M.W\K) f:=actual_end_disk_cover M.A.chart.af
  have hA:cs M.A.h M.a∈ball 0 1:=cs_mem M.A.chart.af.h_pos M.ma
  obtain ⟨J,Jc,Jm,Je,J0⟩:=actual_lift_convex hf (M.openW.sdiff hKc) hS₀ hgd hgm ha hA
    (by change M.A.P (ds M.A.h (cs M.A.h M.a))=g a;rw[ds_cs M.A.chart.af.h_pos M.ma,M.pa,hBase])
  let T:=ds M.A.h ∘ J
  have hTc:ContinuousOn T S₀:=(ds_diff M.A.h).continuousOn.comp Jc Jm
  have hTm:MapsTo T S₀ (S M.A.h):=fun z hz=>ds_mem M.A.chart.af.h_pos (Jm hz)
  have hTe:∀z∈S₀,M.A.P (T z)=g z:=Je
  have hT0:T a=M.a:=by change ds M.A.h (J a)=M.a;rw[J0,ds_cs M.A.chart.af.h_pos M.ma]
  refine ⟨T,hTc,hTm,hTe,hT0,?_,?_⟩
  · intro z hz
    rw[←M.L.proj _ (M.L.maps' (M.R.m (hTm hz))),M.L.right _ (M.R.m (hTm hz)),
      M.R.c _ (hTm hz),id_eq,hTe _ hz]
  · rw[hT0,M.pin]

end GeneralMultibrot.ActualNormalizedFilledEnd
