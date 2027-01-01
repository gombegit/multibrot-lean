/- Private general-degree AL6.3. Whole selected essential inverse
gap, both endpoints periodic: the two real side slides produced
from the actual original near and reversed far representatives
automatically commute. The shared original path pins the
two-end square; no independently chosen matching deck. -/
module
public import GeneralMultibrot.CanonicalActualWholeEssentialAvoidance

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S)
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
set_option maxHeartbeats 1300000

theorem actual_whole_essential_two_pinned_sides {Y:Set ℂ}{M:Filter ℂ}
    {P P' Q Q' T T' R R' U V:ℂ→ℂ}{h j k l e f e' f':ℝ}
    (B':AF Y M Q' l)(L:Lift P P' h j T T')(C:Lift Q Q' k l R R')
    (Ud:DifferentiableOn ℂ U (S h))(Um:MapsTo U (S h) (S k))(Ue:∀z∈S h,Q (U z)=P z)
    (Vd:DifferentiableOn ℂ V (S j))(Vm:MapsTo V (S j) (S l))(Ve:∀z∈S j,Q' (V z)=P' z)
    {J K A A' B B'₀ J' K' J'' K'':Set ℝ}
    (hJ:Convex ℝ J)(hK:Convex ℝ K)
    (old:ProperIdealPath k 0 f J K)(oldrev:ProperIdealPath l 0 f' A A')
    (α:ProperIdealPath h 0 e B B'₀)(αrev:ProperIdealPath j 0 e' univ univ)
    (β:ProperIdealPath h 0 e J' K')(βrev:ProperIdealPath j 0 e' J'' K'')
    (hOld:∀t∈Ioo (0:I) 1,U (α.path t)=old.path t)
    (hOldRev:∀t∈Ioo (0:I) 1,V (αrev.path t)=oldrev.path t)
    (hαRev:∀t∈Ioo (0:I) 1,T (α.path t)=αrev.path (unitInterval.symm t))
    (hOldEq:∀t∈Ioo (0:I) 1,R (old.path t)=oldrev.path (unitInterval.symm t))
    (hβRev:∀t∈Ioo (0:I) 1,T (β.path t)=βrev.path (unitInterval.symm t))
    {x y:ℝ}{z:ℂ}(hx:x∈J)(hz:z.re∈K∧z.im=f)
    (hStart:Tendsto (U∘(actualProperPath β).extend) (𝓝[>] (0:ℝ)) (𝓝[S k] (x:ℂ)))
    (hRev:Tendsto (V∘(actualProperPath βrev).extend) (𝓝[>] (0:ℝ)) (𝓝[S l] (y:ℂ)))
    (hR:Tendsto R' (𝓝[S l] (y:ℂ)) (𝓝 z))
    {D:Set ℂ}(hβ:∀t∈Ioo (0:I) 1,P (β.path t)∈D):
    ∃γ:ProperIdealPath k 0 f J K,(∀t∈Ioo (0:I) 1,Q (γ.path t)∈D)∧
      ∃H:C(I×I,ℂ),(∀t,H (0,t)=old.path t)∧(∀t,H (1,t)=γ.path t)∧
        (∀s,∀t∈Ioo (0:I) 1,H (s,t)∈S k)∧(∀s,(H (s,0)).re∈J∧(H (s,0)).im=0)∧
        ∀s,(H (s,1)).re∈K∧(H (s,1)).im=f:=by
  let v:I:=⟨1/2,by norm_num,by norm_num⟩
  have hv:v∈Ioo (0:I) 1:=by change (0:ℝ)<1/2∧(1/2:ℝ)<1;norm_num
  have hrev:unitInterval.symm v=v:=by apply Subtype.ext;change 1-1/2=(1/2:ℝ);norm_num
  have hPin:R (U (α.path v))=V (T (α.path v)):=by rw[hOld v hv,hOldEq v hv,hαRev v hv,hrev,hOldRev v hv]
  exact actual_whole_essential_avoiding_same_class B' L C Ud Um Ue Vd Vm Ve (α.interior v hv) hPin
    hJ hK old β βrev hβRev hx hz hStart hRev hR hβ

end GeneralMultibrot.CanonicalFullContinuum
