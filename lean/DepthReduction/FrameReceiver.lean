module

public import DepthReduction.PredicateOrigin

/-! # Decoding the right frame that reads a changing wire

A receiver-specific early slot stores the receiver in its destination field.
A probe record stores the receiver as its owner. Native records do not cross
a Hadamard cut. These conventions survive Shannon expansion of the route.
-/

@[expose] public section

namespace DepthReduction.Pairing
open Bank SiteCompiler ProbeProgram

def frameReceiver : Wire → Option SiteId
  | .early s _ _ d | .dataExit s _ d | .write s _ d => some (d.getD s)
  | .station r .. | .probeExit r .. | .lateBell r .. => some r
  | .source .. | .pauliZ .. | .terminal .. => none

private def Reads (r : SiteId) (w : Wire) := ∀ b, nextCut b w → frameReceiver w = some r

private theorem receiver_walk (P : α → Prop) (rail : Bool) (hs : List (Hop α))
    (ok : ∀ h ∈ hs, ∀ p, P (h.incoming rail p) ∧ P (h.outgoing rail p)) (bits : List Bool) (p : ℕ) :
    let result := walk rail hs bits p
    (∀ w ∈ result.2.1, P w) ∧ (∀ w ∈ result.2.2, P w) := by
  induction hs generalizing bits p with
  | nil => simp [walk]
  | cons h hs ih =>
    cases bits with
    | nil => simp [walk]
    | cons b bs =>
      have tail := ih (fun x hx => ok x (List.mem_cons_of_mem _ hx)) bs (p+b.toNat)
      simp only [walk,List.mem_cons,forall_eq_or_imp]
      exact ⟨⟨(ok h (by simp) p).1,tail.1⟩,⟨(ok h (by simp) _).2,tail.2⟩⟩

private theorem from_interp (P : α → Prop) (as : List α) (ca : ∀ w ∈ as, P w)
    (rows : List Bool → List α) (hr : ∀ bs w, w ∈ rows bs → P w) : From P (interpolate as rows) := by
  induction as generalizing rows with
  | nil => exact from_rows _ _ (fun w hw => from_lit (hr [] w hw))
  | cons a as ih =>
    have sub := ih (fun w hw => ca w (List.mem_cons_of_mem _ hw))
    have f := sub (fun bs => rows (false::bs)) (fun bs => hr (false::bs))
    have t := sub (fun bs => rows (true::bs)) (fun bs => hr (true::bs))
    exact from_add f (from_mul (from_lit (ca _ (by simp))) (from_add f t))

variable [DecidableEq α] (cut : α → Bool) (ls : List (OldSite α)) (r : OldSite α)

theorem route_from (sub : List (Fin r.axes.length)) (j : ℕ)
    (i : Fin ((right cut ls r).terms sub).length) (rail : Bool)
    (P : Wire → Prop) (ctrl : ∀ w ∈ ((right cut ls r).terms sub).get i, P w)
    (station : ∀ hop inc b path, P (.station r.id (sub.map Fin.val) j i hop inc b path))
    (exit : ∀ b path, P (.probeExit r.id (sub.map Fin.val) j i b path)) :
    From P (((right cut ls r).route sub j i).compile rail) := by
  let t := ((right cut ls r).terms sub).get i
  let route := (right cut ls r).route sub j i
  have bits : route.controls = t := by
    simp only [route,Right.route,Route.controls,List.map_map,Function.comp_def,t,List.get_eq_getElem]
    exact List.zipIdx_map_fst ..
  apply from_interp
  · rw [bits]; exact ctrl
  · intro bs w hw
    let hops := route.program.map Prod.snd
    have allowed (b : Bool) (h : Hop Wire) (hm : h ∈ hops) (p : ℕ) :
        P (h.incoming b p) ∧ P (h.outgoing b p) := by
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hm
      obtain ⟨⟨c,k⟩,_,rfl⟩ := List.mem_map.mp hx
      exact ⟨station ..,station ..⟩
    have z := (receiver_walk _ rail hops (allowed rail) bs 0).1
    have x := (receiver_walk _ (!rail) hops (allowed (!rail)) bs 0).2
    change w ∈ route.exits rail (walk rail hops bs 0).1 ::
      ((walk rail hops bs 0).2.1 ++ if (walk rail hops bs 0).1 = route.program.length
        then (walk (!rail) hops bs 0).2.2 else []) at hw
    rcases List.mem_cons.mp hw with eq | hw
    · subst w; exact exit ..
    · rcases List.mem_append.mp hw with h | h
      · exact z _ h
      · split at h
        · exact x _ h
        · simp at h

private theorem route_reads (sub : List (Fin r.axes.length)) (j : ℕ)
    (i : Fin ((right cut ls r).terms sub).length) (rail : Bool) :
    From (Reads r.id) (((right cut ls r).route sub j i).compile rail) := by
  let t := ((right cut ls r).terms sub).get i
  apply route_from
  · intro w hw
    change w ∈ t at hw
    have ht := List.get_mem ((right cut ls r).terms sub) i
    obtain ⟨k,_,hk⟩ := List.mem_flatMap.mp ht
    rcases inherited_origin cut ls r k t hk with hn | ⟨_,_,orig⟩
    · rw [hn] at hw
      obtain rfl := List.mem_singleton.mp hw
      simp [Reads,frameReceiver]
    · have := orig w hw
      cases w <;> simp_all [AtReceiver,Reads,nextCut,frameReceiver]
  · intros; simp [Reads,frameReceiver]
  · intros; simp [Reads,frameReceiver]

/-- Any marked variable in an expanded right frame that changes basis
identifies its receiver, even in a product of two shifted Bell labels. -/
theorem right_frame_receiver (i : Fin r.axes.length) {t : List Wire}
    (ht : t ∈ ((right cut ls r).frame i).expand) {w : Wire} (hw : w ∈ t)
    (b : ℕ) (cross : nextCut b w) : frameReceiver w = some r.id := by
  let R := right cut ls r
  have err (s : List (Fin r.axes.length)) (b : Bool) (j : ℕ) : From (Reads r.id) (R.errorAt s b j) := by
    intro term mem
    obtain ⟨p,hp,hm⟩ := List.mem_flatten.mp mem
    obtain ⟨⟨k,_⟩,_,hp⟩ := List.mem_flatMap.mp hp
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hp
    exact route_reads cut ls r s k v b _ hm
  have shift (s : List (Fin r.axes.length)) (b : Bool) (e o : ℕ) :
      From (Reads r.id) (R.shifted s b e o) :=
    from_add (from_add (from_lit (by simp [R,right,Reads,frameReceiver])) (err s b e)) (err s b o)
  have frame : From (Reads r.id) (R.corrected i) := by
    apply from_add (from_add (from_lit (by simp [R,right,Reads,nextCut])) (from_lit (by simp [R,right,Reads,frameReceiver])))
    apply from_rows
    intro s _
    unfold Right.singlet quadratic
    rw [List.map_map]
    apply from_rows
    rintro ⟨e,o⟩ _
    exact from_mul (shift s true e o) (shift s false e o)
  exact (frame t ht).2 w hw b cross

end DepthReduction.Pairing
