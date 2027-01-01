/-  Convert Side's actual based Bdd path family to the precise
physical PieceQc packet. The marked cover coordinates are the
terminal values of the original selected ray/metric lifts. -/
module
public import GeneralMultibrot.ActualB14GeneralSideInterface
public import GeneralMultibrot.ActualB14PieceQcPhysicalNormalization
@[expose] public section
noncomputable section
open Set Function Topology Metric Complex
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.UnboundedDiskMetric
open GeneralMultibrot.ActualB13LandedPathClass GeneralMultibrot.ActualNormalizedFilledEnd
namespace GeneralMultibrot.ActualB14PieceQc
set_option maxHeartbeats 3800000
local notation "𝔻"=>ball (0:ℂ) 1

theorem actual_side_based_piece_packet {ι:Type*}[Fintype ι]{r R C:ℝ}(hr:1<r)(hC:0≤C)
    (P:RoundAtlas ι r)(I:Set ℕ)(k:ι→ℕ)(g:ℕ→ℝ→ℂ)
    (hI:∀i,k i∈I)(hEnd:∀i,g (k i) 1=(P.B i).symm 1)
    (hBdd:ActualSideBdd (pieDomain P.A P.B r) (P.A.symm 1) C I g)
    (x:ℂ)(s:ℝ)(hs:0<s)(hSize:∀z,‖P.A z‖<r→‖z-x‖<R*s)
    (hBigA:s/R≤diam {z:ℂ|‖P.A z‖=1})(hBigB:∀i,s/R≤diam {z:ℂ|‖P.B i z‖=1}):
    ∃A:PhysicalPieceInput ι r R C,A.atlas=P∧A.data.u none=0∧
      (∀i,∃u:ℝ→ℂ,FullPath 𝔻 0 (A.data.u (some i)) u∧EqOn (A.data.p∘u) (g (k i)) (Icc 0 1)):=by
  obtain ⟨p,hp,hp0,hPaths⟩:=hBdd
  have hL(i:ι):∃u:ℝ→ℂ,FullPath 𝔻 0 (u 1) u∧EqOn (p∘u) (g (k i)) (Icc 0 1)∧dd 0 (u 1)≤C:=hPaths (k i) (hI i)
  choose u hu hue hub using hL
  have hO:IsOpen (pieDomain P.A P.B r):=by
    rw[show pieDomain P.A P.B r={z:ℂ|‖P.A z‖<r}∩⋂i:ι,{z:ℂ|1/r<‖P.B i z‖} by ext z;simp[pieDomain]]
    exact (isOpen_lt P.A.continuous.norm continuous_const).inter (isOpen_iInter_of_finite fun i=>isOpen_lt continuous_const (P.B i).continuous.norm)
  let D:Region (ι:=Option ι) r:=⟨pieDomain P.A P.B r,pieCollar P.A P.B,p,hO,hp⟩
  let U:Option ι→ℂ:=fun e=>e.elim 0 (fun i=>u i 1)
  have hU:∀i:Option ι,U i∈𝔻:=by
    rintro (_|i)
    · exact mem_ball_self one_pos
    · exact (hu i).2.1 oI
  have hProj:∀i:Option ι,p (U i)=pieCollar P.A P.B i 1:=by
    rintro (_|i)
    · simpa [U,pieCollar] using hp0
    · exact (hue i oI).trans (hEnd i)
  let M:MarkedRegion (ι:=Option ι) r:=⟨D,U,hU,hProj⟩
  have hUB:∀i:Option ι,dd 0 (U i)≤C:=by
    rintro (_|i)
    · simpa [U,dd_self] using hC
    · exact hub i
  let A:PhysicalPieceInput ι r R C:={
    atlas:=P,data:=M,region:=rfl,collar:=rfl,p0:=by simpa [M,D,pieCollar] using hp0,
    ub:=hUB,x:=x,s:=s,spos:=hs,size:=hSize,bigA:=hBigA,bigB:=hBigB}
  exact ⟨A,rfl,rfl,fun i=>⟨u i,hu i,hue i⟩⟩

end GeneralMultibrot.ActualB14PieceQc
