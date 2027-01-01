/-  Uniform constants over the finitely many possible numbers of
actual physical child holes. The index equivalence is a relabeling
only; cover coordinates and all marked path classes stay literal. -/
module
public import GeneralMultibrot.ActualB14PieceQcPhysicalNormalization
@[expose] public section
noncomputable section
open Set Function Topology Metric Complex
open GeneralMultibrot.ActualNormalizedFilledEnd
namespace GeneralMultibrot.ActualB14PieceQc
set_option maxHeartbeats 4000000

def RoundAtlas.relabel {ι κ:Type*}[Fintype ι][Fintype κ]{r:ℝ}(P:RoundAtlas ι r)(e:κ≃ι):RoundAtlas κ r where
  A:=P.A
  B:=fun i=>P.B (e i)
  nest:=fun i=>P.nest (e i)
  sib:=fun i j h=>P.sib (e i) (e j) (fun he=>h (e.injective he))
  dA:=P.dA
  dB:=fun i=>P.dB (e i)

def Region.relabel {ι κ:Type*}{r:ℝ}(P:Region (ι:=ι) r)(e:κ≃ι):Region (ι:=κ) r where
  O:=P.O
  φ:=fun i=>P.φ (e i)
  p:=P.p
  opn:=P.opn
  cover:=P.cover

def MarkedRegion.relabel {ι κ:Type*}{r:ℝ}(P:MarkedRegion (ι:=ι) r)(e:κ≃ι):MarkedRegion (ι:=κ) r where
  toRegion:=P.toRegion.relabel e
  u:=fun i=>P.u (e i)
  um:=fun i=>P.um (e i)
  proj:=fun i=>P.proj (e i)

def RelativeMap.relabel {ι κ:Type*}{r K:ℝ}{P Q:Region (ι:=ι) r}(D:RelativeMap P Q K)(e:κ≃ι):
    RelativeMap (P.relabel e) (Q.relabel e) K where
  H:=D.H
  I:=D.I
  L:=D.L
  J:=D.J
  hH:=D.hH
  hI:=D.hI
  mH:=D.mH
  mI:=D.mI
  invH:=D.invH
  invI:=D.invI
  qH:=D.qH
  qI:=D.qI
  collarH:=fun i=>D.collarH (e i)
  collarI:=fun i=>D.collarI (e i)
  hL:=D.hL
  hJ:=D.hJ
  mL:=D.mL
  mJ:=D.mJ
  pinL:=D.pinL
  pinJ:=D.pinJ
  sqL:=D.sqL
  sqJ:=D.sqJ
  invL:=D.invL
  invJ:=D.invJ

def PhysicalPieceInput.relabel {ι κ:Type*}[Fintype ι][Fintype κ]{r R C:ℝ}(P:PhysicalPieceInput ι r R C)(e:κ≃ι):
    PhysicalPieceInput κ r R C where
  atlas:=P.atlas.relabel e
  data:=P.data.relabel (Equiv.optionCongr e)
  region:=by
    rw[show (P.data.relabel (Equiv.optionCongr e)).O=P.data.O from rfl,P.region]
    ext z
    change (‖P.atlas.A z‖<r∧∀i:ι,1/r<‖P.atlas.B i z‖)↔(‖P.atlas.A z‖<r∧∀i:κ,1/r<‖P.atlas.B (e i) z‖)
    constructor
    · intro h;exact ⟨h.1,fun i=>h.2 _⟩
    · intro h;exact ⟨h.1,fun i=>by simpa using h.2 (e.symm i)⟩
  collar:=by
    funext i w
    cases i with
    | none=>exact congrFun (congrFun P.collar none) w
    | some i=>exact congrFun (congrFun P.collar (some (e i))) w
  p0:=P.p0
  ub:=fun i=>P.ub (Equiv.optionCongr e i)
  x:=P.x
  s:=P.s
  spos:=P.spos
  size:=P.size
  bigA:=P.bigA
  bigB:=fun i=>P.bigB (e i)

private lemma region_relabel_cancel {ι κ:Type*}{r:ℝ}(P:Region (ι:=ι) r)(e:κ≃ι):
    (P.relabel e).relabel e.symm=P:=by
  cases P with
  | mk O φ p opn cover=>unfold Region.relabel;dsimp only;congr;funext i z;change φ (e (e.symm i)) z=φ i z;rw[e.apply_symm_apply]

theorem actual_unrelabel_relative_map {ι κ:Type*}{r K:ℝ}{P Q:Region (ι:=ι) r}(e:κ≃ι)
    (D:RelativeMap (P.relabel e) (Q.relabel e) K):∃H:RelativeMap P Q K,H.L=D.L:=by
  have retype {X Y:Region (ι:=ι) r}(hX:X=P)(hY:Y=Q)(E:RelativeMap X Y K):
      ∃H:RelativeMap P Q K,H.L=E.L:=by subst X;subst Y;exact ⟨E,rfl⟩
  exact retype (region_relabel_cancel P e) (region_relabel_cancel Q e) (D.relabel e.symm)

/-- One K for every actual piece with at most m selected holes. -/
theorem actual_uniform_physical_piece_bounded_cardinality {r R C:ℝ}(hr:1<r)(hR:0<R)(hC:0≤C)(m:ℕ):
    ∃K:ℝ,2≤K∧∀(ι:Type)[Fintype ι],Fintype.card ι≤m→∀(P Q:PhysicalPieceInput ι r R C),
      (∃N:ℝ,∃H:RelativeMap P.data.toRegion Q.data.toRegion N,∀i,H.L (P.data.u i)=Q.data.u i)→
      ∃H:RelativeMap P.data.toRegion Q.data.toRegion K,∀i,H.L (P.data.u i)=Q.data.u i:=by
  classical
  have hEx(n:Fin (m+1)):=actual_uniform_pieceqc_physical (ι:=Fin n.val) hr hR hC
  choose K hK using hEx
  let L:ℝ:=2+∑i:Fin (m+1),max (K i) 0
  have hL:2≤L:=by dsimp[L];linarith[Finset.sum_nonneg (s:=Finset.univ) (f:=fun i:Fin (m+1)=>max (K i) 0) (fun i _=>le_max_right _ _)]
  refine ⟨L,hL,?_⟩
  intro ι _ hm P Q hEx
  let n:Fin (m+1):=⟨Fintype.card ι,by omega⟩
  let e:Fin n.val≃ι:=(Fintype.equivFin ι).symm
  let P':=P.relabel e
  let Q':=Q.relabel e
  obtain ⟨N,H,hH⟩:=hEx
  obtain ⟨D,hD⟩:=hK n P' Q' ⟨N,H.relabel (Equiv.optionCongr e),fun i=>hH _⟩
  obtain ⟨G,hG⟩:=actual_unrelabel_relative_map (Equiv.optionCongr e) D
  have hL':K n≤L:=by
    have hsum:max (K n) 0≤∑i:Fin (m+1),max (K i) 0:=Finset.single_le_sum (f:=fun i:Fin (m+1)=>max (K i) 0)
      (fun i _=>le_max_right _ _) (Finset.mem_univ n)
    dsimp[L];linarith[(le_max_left (K n) 0)]
  refine ⟨G.weaken hL',?_⟩
  intro i
  change G.L (P.data.u i)=Q.data.u i
  rw[hG]
  have hi:=hD ((Equiv.optionCongr e).symm i)
  change D.L (P.data.u ((Equiv.optionCongr e) ((Equiv.optionCongr e).symm i)))=
    Q.data.u ((Equiv.optionCongr e) ((Equiv.optionCongr e).symm i)) at hi
  rwa[Equiv.apply_symm_apply] at hi

end GeneralMultibrot.ActualB14PieceQc
