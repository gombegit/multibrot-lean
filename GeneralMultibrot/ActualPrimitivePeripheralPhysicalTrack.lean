/- Actual end-track comparison in the original uncompressed physical
older complement. Low strip lifts are constructed from the literal
square, not assumed. A nonzero translation follows from the actual
source winding and terminal essentialness. -/
module
public import GeneralMultibrot.ActualPrimitivePeripheralLowNeighborhood
public import GeneralMultibrot.ActualPrimitivePeripheralPhysicalSquare
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex Metric
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.CanonicalQuadCore (S S_mono)
open GeneralMultibrot.ActualPrimitivePeripheralLoopLift
open GeneralMultibrot.ActualPrimitivePeripheralCompressedSystem
open GeneralMultibrot.ActualPrimitivePeripheralSquareTrack
open GeneralMultibrot.ActualPrimitivePeripheralLowNeighborhood
namespace GeneralMultibrot.ActualPrimitivePeripheralPhysicalTrack
set_option maxHeartbeats 3200000
local notation "B"=>ball (0:ℂ) 1
local notation "I₀"=>unitInterval

def TrackHom (Y O:Set ℂ)(a:I₀→ℂ):Prop:=
  ∃v:C(I₀,ℂ),(∀s,v s∈Y∩O)∧v 0=a 0∧v 1=a 1∧
    ∃K:C(I₀×I₀,ℂ),(∀z,K z∈Y)∧
      (∀s:I₀,K (0,s)=a s)∧(∀s:I₀,K (1,s)=v s)∧
      (∀u:I₀,K (u,0)=a 0)∧∀u:I₀,K (u,1)=a 1

variable {n:ℕ}(D O:Fin n→Set ℂ)
variable {P:Option (Fin n)→ℂ→ℂ}{h:Option (Fin n)→ℝ}
variable (H:Sys (physicalDomain B (fun i=>C ''D i)) (physicalF B (fun i=>C ''D i)) P h)
variable (hY:IsOpen (physicalDomain B (fun i=>C ''D i)))
variable (Lo:∀i,Low D (P:=P) (h:=h) i (O i))

variable {i j:Fin n}(G:C(I₀×I₀,ℂ))(hG:∀z,G z∈(physicalDomain B (fun i=>C ''D i)))
variable (hLoop:∀s:I₀,G (s,1)=G (s,0))(hEss:¬ConstLoop (physicalDomain B (fun i=>C ''D i)) (G.curry 1))
variable (h0:∀t:I₀,G (0,t)∈P (some i) ''S (Lo i).δ)
variable (h1:∀t:I₀,G (1,t)∈P (some j) ''S (Lo j).δ)
variable (a:I₀→ℂ)(ha:∀s:I₀,G (s,0)=C (a s))

include H hY Lo hG hLoop hEss h0 h1 ha in
theorem actual_peripheral_physical_track:(i=j)∧TrackHom ((⋃i,D i)ᶜ) (O i) a:=by
  obtain ⟨α,k,hα,hPrα,hαk⟩:=(Lo i).lift (G.curry 0) h0 (hLoop 0)
  obtain ⟨β,m,hβ,hPrβ,hβm⟩:=(Lo j).lift (G.curry 1) h1 (hLoop 1)
  have hm:m≠0:=by
    intro hz
    apply hEss
    have hβEq:β 1=β 0:=by simpa [hz] using hβm
    exact actual_zero_translation_contracts (H.af (some j))
      (fun t=>S_mono (Lo j).le (hβ t)) hPrβ hβEq
  let δ:Option (Fin n)→ℝ:=fun u=>u.elim (h none) (fun i=>(Lo i).δ)
  have hδ:∀e,δ e≤h e:=by rintro (_|j);exact le_rfl;exact (Lo j).le
  obtain ⟨he,v,hv,hv0,hv1,K,hK,hK0,hK1,hKl,hKr⟩:=
    actual_peripheral_square_track H hY δ hδ (e:=some i) (f:=some j) G hG hLoop α β hα hβ
      (fun t=>(hPrα t).symm) (fun t=>(hPrβ t).symm) hm hαk hβm
  have hij:i=j:=Option.some.inj he
  have hvY(t:I₀):v t∈(physicalDomain B (fun i=>C ''D i)):=by
    obtain ⟨z,hz,he⟩:=hv t
    rw [←he]
    exact (H.af (some i)).maps (S_mono (Lo i).le hz)
  let v':C(I₀,ℂ):=⟨E ∘ v,E_cont.comp_continuous v.continuous (fun t=>(hvY t).1)⟩
  have hv0':v' 0=a 0:=by change E (v 0)=_;rw [hv0,ha,E_C]
  have hv1':v' 1=a 1:=by change E (v 1)=_;rw [hv1,ha,E_C]
  have hvM(t:I₀):v' t∈((⋃i,D i)ᶜ)∩O i:=by
    refine ⟨actual_expand_exterior D (hvY t),?_⟩
    obtain ⟨w,hw,he⟩:=(Lo i).inside (hv t)
    change E (v t)∈O i
    rw [←he,E_C];exact hw
  let K':C(I₀×I₀,ℂ):=⟨E ∘ K,E_cont.comp_continuous K.continuous (fun z=>(hK z).1)⟩
  refine ⟨hij,v',hvM,hv0',hv1',K',fun z=>actual_expand_exterior D (hK z),?_,?_,?_,?_⟩
  · intro s;change E (K (0,s))=a s;rw [hK0,ha,E_C]
  · intro s;change E (K (1,s))=E (v s);rw [hK1]
  · intro u;change E (K (u,0))=a 0;rw [hKl,ha,E_C]
  · intro u;change E (K (u,1))=a 1;rw [hKr,ha,E_C]

end GeneralMultibrot.ActualPrimitivePeripheralPhysicalTrack
#print axioms GeneralMultibrot.ActualPrimitivePeripheralPhysicalTrack.actual_peripheral_physical_track
