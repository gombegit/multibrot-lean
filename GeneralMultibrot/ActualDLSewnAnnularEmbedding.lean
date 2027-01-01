/- The genuinely univalent degree-one strip lift descends to a
holomorphic injection of the literal round source peripheral
annulus into the target peripheral filled disk. The argument
uses true integer deck fibers, not an unproved global physical
projection injectivity. -/
module
public import GeneralMultibrot.ActualDLSewnInjectiveEndTransport
public import GeneralMultibrot.CanonicalPeripheralDescent
@[expose] public section
noncomputable section
open Set Filter Topology Complex Metric Function
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalDeckStrip GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.AnnularCollarCover GeneralMultibrot.AnnularTurnLift
open GeneralMultibrot.BoundedCoverWidth (verticalStrip)
open GeneralMultibrot.BoundedLocalBranches (strip_open)
namespace GeneralMultibrot.ActualDLSewnAnnularEmbedding
set_option maxHeartbeats 2200000

theorem actual_univalent_end_annular_embedding {Y K:Set ℂ}(B:FilledEnd Y K)
    {P F:ℂ→ℂ}{h:ℝ}(hh:0<h)
    (E:EndTransport P B.P F h B.h)(hEi:InjOn E.T (S h)):
    ∃J:ℂ→ℂ,DifferentiableOn ℂ J (roundAnnulus h)∧
      InjOn J (roundAnnulus h)∧MapsTo J (roundAnnulus h) (B.D\B.C)∧
      ∀z∈S h,J (annularExp (-I*z))=B.J (annularExp (-I*E.T z)):=by
  let f:ℂ→ℂ:=fun z=>B.J (annularExp (-I*E.T (I*z)))
  have hv:MapsTo (fun z:ℂ=> I*z) (verticalStrip h) (S h):=rotate_to_horizontal
  have hh₁:MapsTo (fun z:ℂ=>-I*z) (S B.h) (verticalStrip B.h):=rotate_to_vertical
  have hExpM:MapsTo annularExp (verticalStrip B.h) (roundAnnulus B.h):=fun z hz=>annularExp_maps hz
  have hfM:MapsTo f (verticalStrip h) (B.D\B.C):=B.Jbij.mapsTo.comp
    (hExpM.comp (hh₁.comp (E.m.comp hv)))
  have hEd:DifferentiableOn ℂ annularExp (verticalStrip B.h):=fun z _=>(annularExp_deriv z).differentiableAt.differentiableWithinAt
  have hd:DifferentiableOn ℂ f (verticalStrip h):=
    B.Jdiff.comp (hEd.comp ((show DifferentiableOn ℂ (fun z:ℂ=>-I*z) (S B.h) by fun_prop).comp
      (E.d.comp (by fun_prop) hv) (E.m.comp hv)) (hh₁.comp (E.m.comp hv)))
      (hExpM.comp (hh₁.comp (E.m.comp hv)))
  have hPer:∀z∈verticalStrip h,f (z+I)=f z:=by
    intro z hz
    change B.J (annularExp (-I*E.T (I*(z+I))))=B.J (annularExp (-I*E.T (I*z)))
    rw[show I*(z+I)=I*z+(-1:ℤ) by push_cast;linear_combination I_sq,E.int_period (hv hz) (-1)]
    push_cast
    rw[show -I*(E.T (I*z)+(-1:ℂ))=-I*E.T (I*z)+I by ring,annularExp_period]
  have hFib:∀u∈verticalStrip h,∀v∈verticalStrip h,f u=f v→∃n:ℤ,v=u+(n:ℂ)*I:=by
    intro u hu v hv' he
    have hU:=hh₁ (E.m (hv hu))
    have hV:=hh₁ (E.m (hv hv'))
    obtain ⟨n,hn⟩:=annularExp_eq_imp_deck (B.Jbij.injOn (annularExp_maps hU) (annularExp_maps hV) he)
    have hT:E.T (I*v)=E.T (I*u)+(-n:ℤ):=by
      change -I*E.T (I*v)=-I*E.T (I*u)+(n:ℂ)*I at hn
      push_cast
      linear_combination I*hn+(E.T (I*v)-E.T (I*u)+(n:ℂ))*I_sq
    have hTe:E.T (I*v)=E.T (I*u+(-n:ℤ)):=by rw[E.int_period (hv hu) (-n)];exact hT
    have he':I*v=I*u+(-n:ℤ):=hEi (hv hv') (CanonicalIdeal.add_mem (hv hu) (-n)) hTe
    refine ⟨n,?_⟩
    push_cast at he' ⊢
    linear_combination -I*he'+(v-u)*I_sq
  have hfR:∀u∈verticalStrip h,deriv f u≠0:=by
    intro u hu
    let O:=verticalStrip h∩ball u (1/3)
    have hOo:IsOpen O:=(strip_open h).inter isOpen_ball
    have huO:u∈O:=⟨hu,mem_ball_self (by norm_num)⟩
    have hi:InjOn f O:=by
      intro a ha b hb he
      obtain ⟨n,hn⟩:=hFib a ha.1 b hb.1 he
      have hDist:dist b a<1:=by calc
        dist b a≤dist b u+dist u a:=dist_triangle _ _ _
        _<1:=by
          have h₁:=mem_ball.1 hb.2
          have h₂:=mem_ball.1 ha.2
          rw[dist_comm u a];linarith
      have hnabs:|(n:ℝ)|<1:=by
        rw[dist_eq_norm,hn,add_sub_cancel_left,norm_mul,norm_I,mul_one,Complex.norm_intCast] at hDist
        exact_mod_cast hDist
      have hn0:n=0:=by
        have hneg:(-1:ℝ)<(n:ℝ):=(abs_lt.1 hnabs).1
        have hpos:(n:ℝ)<1:=(abs_lt.1 hnabs).2
        have hneg':(-1:ℤ)<n:=by exact_mod_cast hneg
        have hpos':n<1:=by exact_mod_cast hpos
        omega
      simpa [hn0] using hn.symm
    exact TauCeti.deriv_ne_zero_of_injOn (hd.mono inter_subset_left) hOo hi huO
  let A:=strip_cover_of_periodic_holo hh hd hfR hPer hFib
  obtain ⟨J,Jd,Jm,_,hJ⟩:=peripheral_descended_immersion A
  have Ji:InjOn J (roundAnnulus h):=by
    intro u hu v hv' he
    obtain ⟨a,ha,rfl⟩:u∈annularExp ''verticalStrip h:=(annularExp_image h).symm ▸ hu
    obtain ⟨b,hb,rfl⟩:v∈annularExp ''verticalStrip h:=(annularExp_image h).symm ▸ hv'
    rw[hJ _ ha,hJ _ hb] at he
    obtain ⟨n,hn⟩:=hFib _ ha _ hb he
    rw[hn,strip_period_int (fun z _=>annularExp_period z) ha n]
  refine ⟨J,Jd,Ji,(Jm.mono_right (image_subset_iff.2 hfM)),?_⟩
  intro z hz
  rw[hJ _ (rotate_to_vertical hz)]
  dsimp[f];rw[show I*(-I*z)=z by linear_combination (-z)*I_sq]

end GeneralMultibrot.ActualDLSewnAnnularEmbedding
