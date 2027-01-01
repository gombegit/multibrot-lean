/- The filled-end projection on its genuinely annular exterior
inherits homotopy lifts from the original universal strip. This
proof descends through the exact cyclic quotient, and uses only
local injectivity of the physical sewn projection. -/
module
public import GeneralMultibrot.ActualFilledEndDataCore
public import GeneralMultibrot.CanonicalAllMarkedWidthMonotonicity
public import GeneralMultibrot.CanonicalActualAnnularChart
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Maps.OpenQuotient
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex Metric unitInterval
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalDeckStrip GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S isOpen_S)
open GeneralMultibrot.AnnularCollarCover GeneralMultibrot.AnnularTurnLift
open GeneralMultibrot.BoundedCoverWidth (verticalStrip)
open GeneralMultibrot.BoundedLocalBranches (strip_open)
namespace GeneralMultibrot.ActualDLFilledExteriorLift
set_option maxHeartbeats 2200000

/-- The explicit cyclic quotient of the original universal strip
onto the sewn outer annulus, not a new uniformization. -/
theorem actual_filled_outer_strip_quotient {Y K:Set ℂ}(A:FilledEnd Y K):
    let X:=A.D\A.C
    let f:=fun z:ℂ=>A.J (annularExp (-Complex.I*z))
    ∃ fm:MapsTo f (S A.h) X,
      IsOpenQuotientMap fm.restrict ∧
      (∀z∈S A.h,A.Q (f z)=A.P z):=by
  let X:=A.D\A.C
  let f:=fun z:ℂ=>A.J (annularExp (-Complex.I*z))
  have hJr:∀w∈roundAnnulus A.h,deriv A.J w≠0:=fun w hw=>
    TauCeti.deriv_ne_zero_of_injOn A.Jdiff (roundAnnulus_open _) A.Jbij.injOn hw
  have H:=strip_cover_of_conformal_annulus A.U.af.h_pos A.Jdiff hJr A.Jbij
  let hrot:MapsTo (fun z:ℂ=>-Complex.I*z) (S A.h) (verticalStrip A.h):=rotate_to_vertical
  let r:S A.h≃ₜverticalStrip A.h:=
    ⟨⟨hrot.restrict,(fun z=>⟨Complex.I*z,rotate_to_horizontal z.2⟩),
      fun z=>Subtype.ext (by change Complex.I*(-Complex.I*(z:ℂ))=z;linear_combination (-z:ℂ)*I_sq),
      fun z=>Subtype.ext (by change -Complex.I*(Complex.I*(z:ℂ))=z;linear_combination (-z:ℂ)*I_sq)⟩,
      ((continuous_const.mul continuous_subtype_val).subtype_mk _),
      ((continuous_const.mul continuous_subtype_val).subtype_mk _)⟩
  let fm:MapsTo f (S A.h) X:=H.1.maps.comp hrot
  have hSur:Surjective fm.restrict:=by
    intro w
    obtain ⟨u,hu,he⟩:=A.Jbij.surjOn w.2
    obtain ⟨z,hz,hzU⟩:u∈annularExp '' verticalStrip A.h:=annularExp_image A.h ▸ hu
    refine ⟨r.symm ⟨z,hz⟩,Subtype.ext ?_⟩
    change A.J (annularExp (-Complex.I*(Complex.I*z)))=w
    rw[show -Complex.I*(Complex.I*z)=z by linear_combination (-z)*I_sq,hzU,he]
  have hCov:IsCoveringMap fm.restrict:=H.1.cover.comp_homeomorph r
  refine ⟨fm,⟨hSur,hCov.continuous,hCov.isOpenMap⟩,?_⟩
  intro z hz
  change A.Q (A.J (annularExp (-Complex.I*z)))=A.P z
  rw[A.Jproj _ (hrot hz),show Complex.I*(-Complex.I*z)=z by linear_combination (-z)*I_sq]

theorem actual_filled_projection_locally_injective {Y K:Set ℂ}(A:FilledEnd Y K):
    IsLocallyInjective (A.exterior.restrict):=by
  intro z
  have hz:z.val∈A.D:=z.2.1
  have hd:HasStrictDerivAt A.Q (deriv A.Q z) z:=
    (A.Qdiff.analyticAt (A.Dopen.mem_nhds hz)).hasStrictDerivAt
  let e:OpenPartialHomeomorph ℂ ℂ:=(hd.hasStrictFDerivAt_equiv (A.Qregular _ hz)).toOpenPartialHomeomorph A.Q
  have hzU:z.val∈e.source:=(hd.hasStrictFDerivAt_equiv (A.Qregular _ hz)).mem_toOpenPartialHomeomorph_source
  refine ⟨Subtype.val⁻¹'e.source,e.open_source.preimage continuous_subtype_val,hzU,?_⟩
  intro x hx y hy he
  exact Subtype.ext (e.injOn hx hy (congrArg Subtype.val he))

/-- Exact full homotopy lift through the true sewn exterior. The
terminal maps separate all equal-projection fibers of the initial
points. This is deduced from the original universal covering,
not assumed from local immersion. -/
theorem actual_filled_exterior_homotopy {Y K:Set ℂ}(A:FilledEnd Y K)(hY:IsOpen Y)
    (H:C(I×Y,Y))(H0:∀w:Y,H (0,w)=w):
    let X:=A.D\A.C
    let π:X→Y:=fun z=>⟨A.Q z,A.exterior z.2⟩
    ∃G:C(I×X,X),
      (∀z:X,G (0,z)=z)∧
      (∀t:I,∀z:X,π (G (t,z))=H (t,π z))∧
      ∀x y:X,π x=π y→G (1,x)=G (1,y)→x=y:=by
  let X:=A.D\A.C
  let π:X→Y:=fun z=>⟨A.Q z,A.exterior z.2⟩
  obtain ⟨qm,hq,hEq⟩:=actual_filled_outer_strip_quotient A
  let q:S A.h→X:=qm.restrict
  let p:S A.h→Y:=A.U.af.maps.restrict
  have hπq:π∘q=p:=funext fun z=>Subtype.ext (hEq z z.2)
  have hπqe(z:S A.h):π (q z)=p z:=congrFun hπq z
  have hCov:=A.U.af.actual_cover hY
  let F:C(I×S A.h,Y):=H.comp ⟨fun z=>(z.1,p z.2),continuous_fst.prodMk (hCov.continuous.comp continuous_snd)⟩
  have hF0:∀u:S A.h,F (0,u)=p u:=fun u=>H0 _
  let L:=hCov.liftHomotopy F (ContinuousMap.id (S A.h)) hF0
  have hL0(u:S A.h):L (0,u)=u:=hCov.liftHomotopy_zero F (ContinuousMap.id (S A.h)) hF0 u
  have hLE(t:I)(u:S A.h):p (L (t,u))=H (t,p u):=congrFun
    (hCov.liftHomotopy_lifts F (ContinuousMap.id (S A.h)) hF0) (t,u)
  have hπi:=actual_filled_projection_locally_injective A
  have hDesc(u v:S A.h)(he:q u=q v):∀t:I,q (L (t,u))=q (L (t,v)):=by
    have hp:p u=p v:=by exact (hπqe u).symm.trans ((congrArg π he).trans (hπqe v))
    have hu:Continuous (fun t:I=>q (L (t,u))):=hq.continuous.comp (L.continuous.comp (continuous_id.prodMk continuous_const))
    have hv:Continuous (fun t:I=>q (L (t,v))):=hq.continuous.comp (L.continuous.comp (continuous_id.prodMk continuous_const))
    have hE:π∘(fun t:I=>q (L (t,u)))=π∘(fun t:I=>q (L (t,v))):=by
      funext t;change π (q (L (t,u)))=π (q (L (t,v)))
      rw[hπqe,hπqe,hLE,hLE,hp]
    have h0:q (L (0,u))=q (L (0,v)):=by rw[hL0,hL0,he]
    exact congrFun ((T2Space.isSeparatedMap π).eq_of_comp_eq hπi hu hv hE 0 h0)
  choose s hs using hq.surjective
  have hs'(z:X):q (s z)=z:=hs z
  let G₀:I×X→X:=fun z=>q (L (z.1,s z.2))
  have hGq(t:I)(u:S A.h):G₀ (t,q u)=q (L (t,u)):=hDesc _ _ (hs (q u)) t
  have hGc:Continuous G₀:=(IsOpenQuotientMap.id.prodMap hq).isQuotientMap.continuous_iff.2
    ((hq.continuous.comp L.continuous).congr (fun z=>(hGq z.1 z.2).symm))
  let G:C(I×X,X):=⟨G₀,hGc⟩
  have hG0(z:X):G (0,z)=z:=by change q (L (0,s z))=z;rw[hL0,hs']
  have hGE(t:I)(z:X):π (G (t,z))=H (t,π z):=by
    change π (q (L (t,s z)))=H (t,π z)
    rw[hπqe,hLE,←hπqe,hs']
  refine ⟨G,hG0,hGE,?_⟩
  intro x y hp hSame
  change π x=π y at hp
  have hx:Continuous (fun t:I=>G (t,x)):=G.continuous.comp (continuous_id.prodMk continuous_const)
  have hy:Continuous (fun t:I=>G (t,y)):=G.continuous.comp (continuous_id.prodMk continuous_const)
  have he:π∘(fun t:I=>G (t,x))=π∘(fun t:I=>G (t,y)):=by funext t;change π (G (t,x))=π (G (t,y));rw[hGE,hGE,hp]
  have hAll: (fun t:I=>G (t,x))=(fun t:I=>G (t,y)):=
    (T2Space.isSeparatedMap π).eq_of_comp_eq hπi hx hy he 1 hSame
  simpa only [hG0] using congrFun hAll 0

end GeneralMultibrot.ActualDLFilledExteriorLift
