/-  The relative piece comparison is closed under genuine based
compositions. It retains both inverse maps and both normalized
cover lifts. The collar identity is only on the INNER half. -/
module
public import GeneralMultibrot.ActualB14PieceQcLocalGermComposition
public import GeneralMultibrot.ActualB14PieceQcFiniteFiber
public import GeneralMultibrot.ActualB13LiteralAnnularPie
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.UnboundedCuspTheory
open GeneralMultibrot.ActualNormalizedFilledEnd
namespace GeneralMultibrot.ActualB14PieceQc
local notation "𝔻"=>ball (0:ℂ) 1

structure Region {ι:Type*}(r:ℝ) where
  O:Set ℂ
  φ:ι→ℂ→ℂ
  p:ℂ→ℂ
  opn:IsOpen O
  cover:Univ O p

structure MarkedRegion {ι:Type*}(r:ℝ) extends Region (ι:=ι) r where
  u:ι→ℂ
  um:∀i,u i∈𝔻
  proj:∀i,p (u i)=φ i 1

structure RelativeMap {ι:Type*}{r:ℝ}(A B:Region (ι:=ι) r)(K:ℝ) where
  H:ℂ→ℂ
  I:ℂ→ℂ
  L:ℂ→ℂ
  J:ℂ→ℂ
  hH:ContinuousOn H A.O
  hI:ContinuousOn I B.O
  mH:MapsTo H A.O B.O
  mI:MapsTo I B.O A.O
  invH:∀z∈A.O,I (H z)=z
  invI:∀z∈B.O,H (I z)=z
  qH:∀z∈A.O,BoundedLocalQC H z K
  qI:∀z∈B.O,BoundedLocalQC I z K
  collarH:∀i w,1/r<‖w‖→‖w‖≤1→H (A.φ i w)=B.φ i w
  collarI:∀i w,1/r<‖w‖→‖w‖≤1→I (B.φ i w)=A.φ i w
  hL:ContinuousOn L 𝔻
  hJ:ContinuousOn J 𝔻
  mL:MapsTo L 𝔻 𝔻
  mJ:MapsTo J 𝔻 𝔻
  pinL:L 0=0
  pinJ:J 0=0
  sqL:∀z∈𝔻,B.p (L z)=H (A.p z)
  sqJ:∀z∈𝔻,A.p (J z)=I (B.p z)
  invL:∀z∈𝔻,J (L z)=z
  invJ:∀z∈𝔻,L (J z)=z

/-- Both inverses are the literal ones; no use of winding data. -/
def RelativeMap.symm {ι:Type*}{r K:ℝ}{A B:Region (ι:=ι) r}(D:RelativeMap A B K):RelativeMap B A K where
  H:=D.I
  I:=D.H
  L:=D.J
  J:=D.L
  hH:=D.hI
  hI:=D.hH
  mH:=D.mI
  mI:=D.mH
  invH:=D.invI
  invI:=D.invH
  qH:=D.qI
  qI:=D.qH
  collarH:=D.collarI
  collarI:=D.collarH
  hL:=D.hJ
  hJ:=D.hL
  mL:=D.mJ
  mJ:=D.mL
  pinL:=D.pinJ
  pinJ:=D.pinL
  sqL:=D.sqJ
  sqJ:=D.sqL
  invL:=D.invJ
  invJ:=D.invL

/-- Composing two comparisons multiplies the local constants, but
only a fixed number of comparisons is used in compactness. -/
def RelativeMap.comp {ι:Type*}{r K M:ℝ}{A B C:Region (ι:=ι) r}
    (F:RelativeMap A B K)(G:RelativeMap B C M):RelativeMap A C (M*K) where
  H:=G.H∘F.H
  I:=F.I∘G.I
  L:=G.L∘F.L
  J:=F.J∘G.J
  hH:=G.hH.comp F.hH F.mH
  hI:=F.hI.comp G.hI G.mI
  mH:=G.mH.comp F.mH
  mI:=F.mI.comp G.mI
  invH:=by intro z hz;simp only[Function.comp_apply,G.invH _ (F.mH hz),F.invH _ hz]
  invI:=by intro z hz;simp only[Function.comp_apply,F.invI _ (G.mI hz),G.invI _ hz]
  qH:=fun z hz=>BoundedLocalQC.comp (F.hH.continuousAt (A.opn.mem_nhds hz)) (F.qH z hz) (G.qH _ (F.mH hz))
  qI:=fun z hz=>(BoundedLocalQC.comp (G.hI.continuousAt (C.opn.mem_nhds hz)) (G.qI z hz) (F.qI _ (G.mI hz))).mono (by rw[mul_comm])
  collarH:=by intro i w hw hw';change G.H (F.H (A.φ i w))=C.φ i w;rw[F.collarH _ _ hw hw',G.collarH _ _ hw hw']
  collarI:=by intro i w hw hw';change F.I (G.I (C.φ i w))=A.φ i w;rw[G.collarI _ _ hw hw',F.collarI _ _ hw hw']
  hL:=G.hL.comp F.hL F.mL
  hJ:=F.hJ.comp G.hJ G.mJ
  mL:=G.mL.comp F.mL
  mJ:=F.mJ.comp G.mJ
  pinL:=by simp only[Function.comp_apply,F.pinL,G.pinL]
  pinJ:=by simp only[Function.comp_apply,G.pinJ,F.pinJ]
  sqL:=by intro z hz;change C.p (G.L (F.L z))=G.H (F.H (A.p z));rw[G.sqL _ (F.mL hz),F.sqL _ hz]
  sqJ:=by intro z hz;change A.p (F.J (G.J z))=F.I (G.I (C.p z));rw[F.sqJ _ (G.mJ hz),G.sqJ _ hz]
  invL:=by intro z hz;simp only[Function.comp_apply,G.invL _ (F.mL hz),F.invL _ hz]
  invJ:=by intro z hz;simp only[Function.comp_apply,F.invJ _ (G.mJ hz),G.invJ _ hz]

/-- The exact tuple selection needed in PieceQc. One transported
source tuple and target tuple must agree, not just their cardinality. -/
theorem actual_relative_map_from_same_transported_marks {ι:Type*}{r K M N:ℝ}
    {A B A' B' P Q:Region (ι:=ι) r}
    (D:RelativeMap A P K)(D':RelativeMap A' P K)
    (E:RelativeMap B Q M)(E':RelativeMap B' Q M)
    (H:RelativeMap A' B' N)
    {u v u' v':ι→ℂ}(hu:∀i,u i∈𝔻)(hv:∀i,v i∈𝔻)
    (hu':∀i,u' i∈𝔻)(hv':∀i,v' i∈𝔻)
    (hU:∀i,D.L (u i)=D'.L (u' i))(hV:∀i,E.L (v i)=E'.L (v' i))
    (hH:∀i,H.L (u' i)=v' i):
    ∃G:RelativeMap A B (M*(M*(N*(K*K)))),∀i,G.L (u i)=v i:=by
  let G:=(((D.comp D'.symm).comp H).comp E').comp E.symm
  refine ⟨G,?_⟩
  intro i
  change E.J (E'.L (H.L (D'.J (D.L (u i)))))=v i
  rw[hU i,D'.invL _ (hu' i),hH i,←hV i,E.invL _ (hv i)]

end GeneralMultibrot.ActualB14PieceQc
