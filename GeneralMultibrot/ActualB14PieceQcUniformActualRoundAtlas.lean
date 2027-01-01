/-  Uniform PieceQc on actual normalized round-chart pieces.
The logical conclusion is unconditional once one nonuniform
relative comparison exists for each actual pair. The compactness
argument retains the literal normalized cover pins throughout. -/
module
public import GeneralMultibrot.ActualB14PieceQcOneFixedAtlas
public import GeneralMultibrot.ActualB14PieceQcRoundPatchAlternative
public import GeneralMultibrot.ActualB14PieceQcFiniteLabelCompactness
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.UnboundedDiskMetric
open GeneralMultibrot.ActualNormalizedFilledEnd
open GeneralMultibrot.OffOneInverseLimitTools
namespace GeneralMultibrot.ActualB14PieceQc
set_option maxHeartbeats 4800000

structure PieceInput (ι:Type*)[Fintype ι](r R C s:ℝ) where
  atlas:RoundAtlas ι r
  data:MarkedRegion (ι:=Option ι) r
  region:data.O=pieDomain atlas.A atlas.B r
  collar:data.φ=pieCollar atlas.A atlas.B
  p0:data.p 0=data.φ none 1
  size:∀z,‖atlas.A z‖<r→‖z‖<R
  bigA:1/R≤diam {z:ℂ|‖atlas.A z‖=1}
  bigB:∀i,1/R≤diam {z:ℂ|‖atlas.B i z‖=1}
  srange:s≤1/R
  ub:∀i,dd 0 (data.u i)≤C

private theorem piece_input_geometry {ι:Type*}[Fintype ι]{r R C s:ℝ}(hr:1<r)
    (P:PieceInput ι r R C s):
    (∀z∈P.data.O,‖z‖≤R)∧
    (∀i w,w∈pieAnn r→‖pieCollar P.atlas.A P.atlas.B i w‖≤R)∧
    (∀i,s≤diam (pieCollar P.atlas.A P.atlas.B i '' sphere (0:ℂ) 1))∧
    (∀i,DifferentiableOn ℂ (pieCollar P.atlas.A P.atlas.B i) (pieAnn r))∧
    (∀i,InjOn (pieCollar P.atlas.A P.atlas.B i) (pieAnn r))∧
    (∀i j,i≠j→Disjoint (pieCollar P.atlas.A P.atlas.B i '' pieAnn r) (pieCollar P.atlas.A P.atlas.B j '' pieAnn r)):=by
  obtain ⟨⟨_,_,hOb⟩,hHol,hInj,hSub,hDis,hBig,_⟩:=actual_literal_annular_pie P.atlas.A P.atlas.B hr
    P.atlas.nest P.atlas.sib P.atlas.dA P.atlas.dB P.size P.bigA P.bigB
  refine ⟨?_,?_,fun i=>P.srange.trans (hBig i),hHol,hInj,hDis⟩
  · intro z hz
    exact (mem_ball_zero_iff.1 (hOb (P.region ▸ hz))).le
  · intro i w hw
    exact (mem_ball_zero_iff.1 (hOb (hSub i (mem_image_of_mem _ hw)))).le

/-- One sequence of actual source pieces has one fixed reference
piece and a uniformly bounded family of exact based transports. -/
theorem actual_pieceinput_eventual_transport {ι:Type*}[Fintype ι]{r R C s ρ:ℝ}
    (hρ:1<ρ)(hρr:ρ<r)(hR:0<R)(hC:0≤C)(hs:0<s)
    (P:ℕ→PieceInput ι r R C s)(𝒰:Ultrafilter ℕ):
    ∃m:ℕ,∃K B:ℝ,∀ᶠ n in (𝒰:Filter ℕ),
      ∃D:RelativeMap (P n).data.toRegion (P m).data.toRegion K,
      ∀i,dd 0 (D.L ((P n).data.u i))≤B:=by
  have hr:=hρ.trans hρr
  let geo:=fun n=>piece_input_geometry hr (P n)
  obtain ⟨m,K,g,hK,hConv,hg,hgi,hEv⟩:=actual_one_fixed_reference_ambient hρ hρr (fun n=>(P n).atlas) R s hs
    (fun n=> (geo n).2.1) (fun n=>(geo n).2.2.1) (fun n=>(geo n).2.2.2.1)
    (fun n=>(geo n).2.2.2.2.1) (fun n=>(geo n).2.2.2.2.2) 𝒰
  obtain ⟨e,he,δ,hδ,hAlt⟩:=actual_round_patch_local_piece_alternative (P m).atlas hρ hρr
    (show 0≤K by linarith)
  obtain ⟨B,hB⟩:=actual_uniform_piece_endpoint_bound hR hC he hδ (show 0≤K by linarith)
  refine ⟨m,K,B,?_⟩
  filter_upwards[hEv] with n hn
  obtain ⟨H,β,γ,hH,hI,hβ,hγ,hBand,hLip⟩:=hn
  obtain ⟨D,hD,_⟩:=actual_roundPatch_relative_map (P n).atlas (P m).atlas hρ hρr H hBand hH hI hβ hγ hK
    (P n).data.toRegion (P m).data.toRegion (P n).region (P m).region (P n).collar (P m).collar (P n).p0 (P m).p0
  have hAlt':LocalPieceAlternative (P n).data.O (P m).data.O D.H e δ K:=by
    rw[(P n).region,(P m).region,hD]
    exact hAlt (P n).atlas H hBand (fun x y=>(hLip x y).2)
  refine ⟨D,?_⟩
  intro i
  exact hB (P n).data.cover (P m).data.cover (geo n).1 D.hH D.mH D.hL D.mL D.pinL D.sqL hAlt'
    ((P n).data.u i) (mem_ball_zero_iff.1 ((P n).data.um i)) ((P n).ub i)

def RelativeMap.weaken {ι:Type*}{r K M:ℝ}{P Q:Region (ι:=ι) r}(H:RelativeMap P Q K)(hK:K≤M):
    RelativeMap P Q M:={H with qH:=fun z hz=>(H.qH z hz).mono hK,qI:=fun z hz=>(H.qI z hz).mono hK}

/-- Uniform local quasiconformality for ALL actual normalized
round pieces, preserving precisely the originally given tuple
of normalized cover endpoints. The constant depends only on
r,R,C,s and fixed finite indexing type, not depth or period. -/
theorem actual_uniform_pieceqc_on_round_atlas {ι:Type*}[Fintype ι]{r R C s:ℝ}
    (hr:1<r)(hR:0<R)(hC:0≤C)(hs:0<s):∃K:ℝ,∀(A B:PieceInput ι r R C s),
    (∃N:ℝ,∃H:RelativeMap A.data.toRegion B.data.toRegion N,∀i,H.L (A.data.u i)=B.data.u i)→
    ∃H:RelativeMap A.data.toRegion B.data.toRegion K,∀i,H.L (A.data.u i)=B.data.u i:=by
  classical
  by_contra! hBad
  have hEx(n:ℕ):∃A B:PieceInput ι r R C s,
      (∃N:ℝ,∃H:RelativeMap A.data.toRegion B.data.toRegion N,∀i,H.L (A.data.u i)=B.data.u i)∧
      ¬∃H:RelativeMap A.data.toRegion B.data.toRegion (n:ℝ),∀i,H.L (A.data.u i)=B.data.u i:=by
    obtain ⟨A,B,H,hn⟩:=hBad n
    refine ⟨A,B,H,?_⟩
    rintro ⟨G,hG⟩
    obtain ⟨i,hi⟩:=hn G
    exact hi (hG i)
  choose A B hEx hNo using hEx
  obtain ⟨𝒰,h𝒰⟩:=Filter.exists_ultrafilter_le (atTop:Filter ℕ)
  let ρ:ℝ:=(1+r)/2
  have hρ:1<ρ:=by dsimp[ρ];linarith
  have hρr:ρ<r:=by dsimp[ρ];linarith
  obtain ⟨a,K,C',hF⟩:=actual_pieceinput_eventual_transport hρ hρr hR hC hs A 𝒰
  obtain ⟨b,L,D',hG⟩:=actual_pieceinput_eventual_transport hρ hρr hR hC hs B 𝒰
  obtain ⟨ψ,hψ,hψ'⟩:=exists_subseq h𝒰 (fun m:ℕ=> (hF.and hG).and ((eventually_ge_atTop m).filter_mono h𝒰))
  have hFE(i:ℕ):∃D:RelativeMap (A (ψ i)).data.toRegion (A a).data.toRegion K,
      ∀j,dd 0 (D.L ((A (ψ i)).data.u j))≤C':=(hψ' i).1.1
  have hGE(i:ℕ):∃D:RelativeMap (B (ψ i)).data.toRegion (B b).data.toRegion L,
      ∀j,dd 0 (D.L ((B (ψ i)).data.u j))≤D':=(hψ' i).1.2
  choose F hF' using hFE
  choose G hG' using hGE
  have hNo'(i:ℕ)(N:ℝ)(hN:N ≤ (i:ℝ)):¬∃H:RelativeMap (A (ψ i)).data.toRegion (B (ψ i)).data.toRegion N,
      ∀j,H.L ((A (ψ i)).data.u j)=(B (ψ i)).data.u j:=by
    rintro ⟨H,hH⟩
    exact hNo (ψ i) ⟨H.weaken (hN.trans (by exact_mod_cast (hψ' i).2)),hH⟩
  exact actual_pieceqc_from_fixed_atlas_sequence hr (fun n=>(A (ψ n)).data) (fun n=>(B (ψ n)).data)
    (A a).data.toRegion (B b).data.toRegion K L C' D' F G hF' hG' (fun n=>hEx (ψ n)) hNo'

end GeneralMultibrot.ActualB14PieceQc
