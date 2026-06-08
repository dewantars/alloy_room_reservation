module RoomReservationSystem

abstract sig Role {}
one sig NormalUser, Administrator extends Role {}

abstract sig ReservationStatus {}
one sig Pending, Confirmed, Cancelled extends ReservationStatus {}

sig User {
    role: one Role
}

sig Room {}

sig TimeSlot {}

sig Reservation {
    reserver: one User,
    room: one Room,
    slot: one TimeSlot,
    status: one ReservationStatus
}

/*
========================
PREDICATE / FUNCTION
========================
*/

pred ActiveReservation[r: Reservation] {
    r.status = Pending or r.status = Confirmed
}

pred createReservation[u: User, rm: Room, ts: TimeSlot, r: Reservation] {
    u.role = NormalUser
    r.reserver = u
    r.room = rm
    r.slot = ts
    r.status = Pending

    no other: Reservation |
        other != r and
        other.room = rm and
        other.slot = ts and
        ActiveReservation[other]
}

pred confirmReservation[a: User, r: Reservation] {
    a.role = Administrator
    r.status = Pending
}

pred cancelReservation[u: User, r: Reservation] {
    r.reserver = u
    ActiveReservation[r]
}

pred roomAvailable[rm: Room, ts: TimeSlot] {
    no r: Reservation |
        r.room = rm and
        r.slot = ts and
        ActiveReservation[r]
}

/*
========================
FACTS / CONSTRAINTS
========================
*/

fact OnlyNormalUserCanReserve {
    all r: Reservation | r.reserver.role = NormalUser
}

fact NoDoubleConfirmedBooking {
    all disj r1, r2: Reservation |
        not (r1.room = r2.room and r1.slot = r2.slot and
             r1.status = Confirmed and r2.status = Confirmed)
}

fact NoDoubleActiveBooking {
    all disj r1, r2: Reservation |
        not (r1.room = r2.room and r1.slot = r2.slot and
             ActiveReservation[r1] and ActiveReservation[r2])
}

fact NoDuplicateActiveReservationBySameUser {
    all disj r1, r2: Reservation |
        not (r1.reserver = r2.reserver and
             r1.room = r2.room and
             r1.slot = r2.slot and
             ActiveReservation[r1] and ActiveReservation[r2])
}

fact CancelledIsNotActive {
    all r: Reservation |
        r.status = Cancelled implies not ActiveReservation[r]
}

fact ReservationCompleteness {
    all r: Reservation |
        one r.reserver and one r.room and one r.slot and one r.status
}

fact AdminCannotReserve {
    no r: Reservation | r.reserver.role = Administrator
}

fact ReservationNeedsNormalUser {
    some Reservation implies some u: User | u.role = NormalUser
}

fact UniqueActiveRoomSlotPair {
    all rm: Room, ts: TimeSlot |
        lone r: Reservation |
            r.room = rm and r.slot = ts and ActiveReservation[r]
}

fact EveryConfirmedReservationIsActive {
    all r: Reservation |
        r.status = Confirmed implies ActiveReservation[r]
}

/*
========================
ASSERTIONS
========================
*/

assert NoRoomDoubleBooked {
    all disj r1, r2: Reservation |
        not (r1.room = r2.room and r1.slot = r2.slot and
             ActiveReservation[r1] and ActiveReservation[r2])
}

assert AdminNeverReserves {
    no r: Reservation | r.reserver.role = Administrator
}

assert CancelledReservationNotActive {
    all r: Reservation |
        r.status = Cancelled implies not ActiveReservation[r]
}

assert ActiveRoomSlotIsUnique {
    all rm: Room, ts: TimeSlot |
        lone r: Reservation |
            r.room = rm and r.slot = ts and ActiveReservation[r]
}

assert ConfirmedReservationIsActive {
    all r: Reservation |
        r.status = Confirmed implies ActiveReservation[r]
}

/*
========================
RUN / CHECK SCENARIOS
========================
*/

run {} for 5

run {
    some u: User, rm: Room, ts: TimeSlot, r: Reservation |
        createReservation[u, rm, ts, r]
} for 5

run {
    some rm: Room, ts: TimeSlot |
        roomAvailable[rm, ts]
} for 5

run {
    some a: User, r: Reservation |
        confirmReservation[a, r]
} for 5

run {
    some u: User, r: Reservation |
        cancelReservation[u, r]
} for 5

check NoRoomDoubleBooked for 5

check AdminNeverReserves for 5

check CancelledReservationNotActive for 5

check ActiveRoomSlotIsUnique for 5

check ConfirmedReservationIsActive for 5
