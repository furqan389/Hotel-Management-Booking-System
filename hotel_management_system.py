#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
HOTEL MANAGEMENT & BOOKING SYSTEM
University of Layyah | BS Artificial Intelligence | Data Structures (3rd Semester)

Run:   python hotel_management_system.py        (no extra installation needed - Tkinter is built in)

DATA STRUCTURES USED (and where)
--------------------------------
Array ............... ROOM_TYPES (categories), room master list, status/summary counters
Classes ............. Room, Customer, Booking, Payment
Singly Linked List .. customer records
Doubly Linked List .. booking records (forward + backward traversal)
Stack ............... operation history / UNDO
Queue ............... waiting list (FIFO)
Binary Search Tree .. room index (by room no), customer index (by ID), booking index (by ID)
Hash Table .......... direct lookup of rooms / customers / bookings (chaining for collisions)
Searching ........... linear search + binary search (+ BST and hash lookup)
Sorting ............. bubble, selection, insertion sort
Traversals .......... inorder / preorder / postorder (BST), linked-list traversal
"""
import csv
import json
import os
import time
import tkinter as tk
from datetime import date, datetime, timedelta
from tkinter import filedialog, messagebox, ttk

APP_NAME = "Layyah Grand Hotel"
DATA_FILE = os.path.join(os.path.dirname(os.path.abspath(__file__)), "hotel_data.json")

# ----------------------------------------------------------------------------
# THEME
# ----------------------------------------------------------------------------
C = dict(bg="#f1f5f9", card="#ffffff", side="#0f172a", side2="#1e293b", gold="#f59e0b",
         primary="#2563eb", text="#0f172a", muted="#64748b", border="#e2e8f0",
         good="#16a34a", bad="#dc2626", warn="#d97706", purple="#7c3aed", teal="#0d9488")


def font(size=10, bold=False):
    return ("Segoe UI", size, "bold" if bold else "normal")


def shade(hex_color, f=0.88):
    h = hex_color.lstrip("#")
    r, g, b = [int(h[i:i + 2], 16) for i in (0, 2, 4)]
    return "#%02x%02x%02x" % (int(r * f), int(g * f), int(b * f))


SCALE = 1.0          # screen-DPI factor (set by App at start-up)


def px(n):
    return int(n * SCALE)


def lerp_color(c1, c2, t):
    a = [int(c1[i:i + 2], 16) for i in (1, 3, 5)]
    b = [int(c2[i:i + 2], 16) for i in (1, 3, 5)]
    return "#%02x%02x%02x" % tuple(int(a[i] + (b[i] - a[i]) * t) for i in range(3))


def draw_gradient(cv, w, h, c1, c2, step=4):
    for x in range(0, w, step):
        cv.create_rectangle(x, 0, x + step, h, fill=lerp_color(c1, c2, x / max(w, 1)), outline="")


# ============================================================================
#  PART 1 : DATA STRUCTURES (written from scratch)
# ============================================================================
class LNode:
    """Node used by linked lists and queue."""
    __slots__ = ("data", "next", "prev")

    def __init__(self, data):
        self.data = data
        self.next = None
        self.prev = None


class SinglyLinkedList:
    """Singly linked list - used for CUSTOMER records."""

    def __init__(self):
        self.head = None
        self.tail = None
        self.size = 0

    def append(self, data):                     # insertion at end  O(1)
        node = LNode(data)
        if self.head is None:
            self.head = self.tail = node
        else:
            self.tail.next = node
            self.tail = node
        self.size += 1

    def remove(self, pred):                     # deletion  O(n)
        prev, cur = None, self.head
        while cur:
            if pred(cur.data):
                if prev:
                    prev.next = cur.next
                else:
                    self.head = cur.next
                if cur is self.tail:
                    self.tail = prev
                self.size -= 1
                return cur.data
            prev, cur = cur, cur.next
        return None

    def __iter__(self):                         # traversal  O(n)
        cur = self.head
        while cur:
            yield cur.data
            cur = cur.next

    def __len__(self):
        return self.size


class DoublyLinkedList:
    """Doubly linked list - used for BOOKING records (forward & backward traversal)."""

    def __init__(self):
        self.head = None
        self.tail = None
        self.size = 0

    def append(self, data):
        node = LNode(data)
        if self.head is None:
            self.head = self.tail = node
        else:
            node.prev = self.tail
            self.tail.next = node
            self.tail = node
        self.size += 1

    def remove(self, pred):
        cur = self.head
        while cur:
            if pred(cur.data):
                if cur.prev:
                    cur.prev.next = cur.next
                else:
                    self.head = cur.next
                if cur.next:
                    cur.next.prev = cur.prev
                else:
                    self.tail = cur.prev
                self.size -= 1
                return cur.data
            cur = cur.next
        return None

    def __iter__(self):
        cur = self.head
        while cur:
            yield cur.data
            cur = cur.next

    def reverse(self):                          # backward traversal using prev pointers
        cur = self.tail
        while cur:
            yield cur.data
            cur = cur.prev

    def __len__(self):
        return self.size


class Stack:
    """LIFO stack - used for operation history / UNDO."""

    def __init__(self):
        self.items = []

    def push(self, x):
        self.items.append(x)

    def pop(self):
        return self.items.pop() if self.items else None

    def peek(self):
        return self.items[-1] if self.items else None

    def is_empty(self):
        return not self.items

    def __len__(self):
        return len(self.items)


class Queue:
    """FIFO queue (linked nodes) - used for the WAITING LIST."""

    def __init__(self):
        self.head = None
        self.tail = None
        self.size = 0

    def enqueue(self, data):
        node = LNode(data)
        if self.tail:
            self.tail.next = node
        else:
            self.head = node
        self.tail = node
        self.size += 1

    def dequeue(self):
        if not self.head:
            return None
        node = self.head
        self.head = node.next
        if not self.head:
            self.tail = None
        self.size -= 1
        return node.data

    def peek(self):
        return self.head.data if self.head else None

    def is_empty(self):
        return self.size == 0

    def to_list(self):
        out, cur = [], self.head
        while cur:
            out.append(cur.data)
            cur = cur.next
        return out

    def __len__(self):
        return self.size


class BSTNode:
    __slots__ = ("key", "value", "left", "right")

    def __init__(self, key, value):
        self.key, self.value, self.left, self.right = key, value, None, None


class BST:
    """Binary Search Tree - index of rooms / customers / bookings."""

    def __init__(self):
        self.root = None
        self.size = 0
        self.last_steps = 0

    def insert(self, key, value):
        if self.root is None:
            self.root = BSTNode(key, value)
            self.size += 1
            return
        cur = self.root
        while True:
            if key == cur.key:
                cur.value = value
                return
            if key < cur.key:
                if cur.left is None:
                    cur.left = BSTNode(key, value)
                    self.size += 1
                    return
                cur = cur.left
            else:
                if cur.right is None:
                    cur.right = BSTNode(key, value)
                    self.size += 1
                    return
                cur = cur.right

    def search(self, key):
        cur, steps = self.root, 0
        while cur:
            steps += 1
            if key == cur.key:
                self.last_steps = steps
                return cur.value
            cur = cur.left if key < cur.key else cur.right
        self.last_steps = max(steps, 1)
        return None

    def delete(self, key):
        self.root, deleted = self._delete(self.root, key)
        if deleted:
            self.size -= 1

    def _delete(self, node, key):
        if node is None:
            return None, False
        if key < node.key:
            node.left, d = self._delete(node.left, key)
            return node, d
        if key > node.key:
            node.right, d = self._delete(node.right, key)
            return node, d
        if node.left is None:
            return node.right, True
        if node.right is None:
            return node.left, True
        succ = node.right                       # inorder successor
        while succ.left:
            succ = succ.left
        node.key, node.value = succ.key, succ.value
        node.right, _ = self._delete(node.right, succ.key)
        return node, True

    def inorder(self):
        out = []

        def go(n):
            if n:
                go(n.left)
                out.append((n.key, n.value))
                go(n.right)
        go(self.root)
        return out

    def preorder(self):
        out = []

        def go(n):
            if n:
                out.append((n.key, n.value))
                go(n.left)
                go(n.right)
        go(self.root)
        return out

    def postorder(self):
        out = []

        def go(n):
            if n:
                go(n.left)
                go(n.right)
                out.append((n.key, n.value))
        go(self.root)
        return out

    def height(self):
        def h(n):
            return 0 if n is None else 1 + max(h(n.left), h(n.right))
        return h(self.root)


class HashTable:
    """Hash table with separate chaining (collision handling) and auto-resize."""

    def __init__(self, size=11):
        self.size = size
        self.buckets = [[] for _ in range(size)]
        self.count = 0
        self.collisions = 0
        self.last_probes = 0

    def _hash(self, key):                       # polynomial rolling hash
        h = 0
        for ch in str(key):
            h = (h * 31 + ord(ch)) % self.size
        return h

    def put(self, key, value):
        b = self.buckets[self._hash(key)]
        for pair in b:
            if pair[0] == key:
                pair[1] = value
                return
        if b:
            self.collisions += 1
        b.append([key, value])
        self.count += 1
        if self.count / self.size > 0.75:
            self._resize()

    def get(self, key):
        probes = 0
        for k, v in self.buckets[self._hash(key)]:
            probes += 1
            if k == key:
                self.last_probes = probes
                return v
        self.last_probes = max(probes, 1)
        return None

    def remove(self, key):
        b = self.buckets[self._hash(key)]
        for i, pair in enumerate(b):
            if pair[0] == key:
                b.pop(i)
                self.count -= 1
                return True
        return False

    def _resize(self):
        old = [p for b in self.buckets for p in b]
        self.size = self.size * 2 + 1
        self.buckets = [[] for _ in range(self.size)]
        self.count = 0
        self.collisions = 0
        for k, v in old:
            self.put(k, v)

    def load_factor(self):
        return self.count / self.size


# ============================================================================
#  PART 2 : ALGORITHMS (searching & sorting)
# ============================================================================
def out_of_order(x, y, key, desc):
    return key(x) < key(y) if desc else key(x) > key(y)


def bubble_sort(arr, key, desc=False):
    a, comps, swaps, n = list(arr), 0, 0, len(arr)
    for i in range(n - 1):
        swapped = False
        for j in range(n - 1 - i):
            comps += 1
            if out_of_order(a[j], a[j + 1], key, desc):
                a[j], a[j + 1] = a[j + 1], a[j]
                swaps += 1
                swapped = True
        if not swapped:
            break
    return a, comps, swaps


def selection_sort(arr, key, desc=False):
    a, comps, swaps, n = list(arr), 0, 0, len(arr)
    for i in range(n - 1):
        best = i
        for j in range(i + 1, n):
            comps += 1
            if out_of_order(a[best], a[j], key, desc):
                best = j
        if best != i:
            a[i], a[best] = a[best], a[i]
            swaps += 1
    return a, comps, swaps


def insertion_sort(arr, key, desc=False):
    a, comps, swaps = list(arr), 0, 0
    for i in range(1, len(a)):
        cur, j = a[i], i - 1
        while j >= 0:
            comps += 1
            if out_of_order(a[j], cur, key, desc):
                a[j + 1] = a[j]
                swaps += 1
                j -= 1
            else:
                break
        a[j + 1] = cur
    return a, comps, swaps


def linear_search(arr, pred):
    """Scan every element (works on unsorted data). Returns (matches, comparisons)."""
    out, comps = [], 0
    for x in arr:
        comps += 1
        if pred(x):
            out.append(x)
    return out, comps


def binary_search(arr, key_fn, target):
    """arr must be SORTED by key_fn. Returns (item or None, comparisons)."""
    lo, hi, comps = 0, len(arr) - 1, 0
    while lo <= hi:
        mid = (lo + hi) // 2
        comps += 1
        k = key_fn(arr[mid])
        if k == target:
            return arr[mid], comps
        if k < target:
            lo = mid + 1
        else:
            hi = mid - 1
    return None, comps


# ============================================================================
#  PART 3 : ENTITIES (classes)
# ============================================================================
ROOM_TYPES = [("Single", 5000), ("Double", 8000), ("Deluxe", 12000), ("Suite", 20000)]  # ARRAY
ROOM_STATUSES = ["Available", "Booked", "Occupied", "Maintenance"]
ACTIVE = ("Confirmed", "Checked-In")


class Room:
    def __init__(self, number, rtype, price, floor, status="Available"):
        self.number, self.rtype, self.price, self.floor, self.status = number, rtype, float(price), int(floor), status

    def to_dict(self):
        return dict(self.__dict__)


class Customer:
    def __init__(self, cid, name, contact, cnic, history=None):
        self.cid, self.name, self.contact, self.cnic = cid, name, contact, cnic
        self.history = history if history is not None else []

    def to_dict(self):
        return dict(self.__dict__)


class Booking:
    def __init__(self, bid, cid, room_no, check_in, check_out, status="Confirmed", rate=0, charges=None, paid=False):
        self.bid, self.cid, self.room_no = bid, cid, room_no
        self.check_in, self.check_out, self.status = check_in, check_out, status
        self.rate = float(rate)
        self.charges = charges if charges is not None else []     # [[description, amount], ...]
        self.paid = paid

    def to_dict(self):
        return dict(self.__dict__)


class Payment:
    def __init__(self, pid, bid, amount, method, paid_on):
        self.pid, self.bid, self.amount, self.method, self.paid_on = pid, bid, float(amount), method, paid_on

    def to_dict(self):
        return dict(self.__dict__)


def parse_date(text, label="Date"):
    try:
        return datetime.strptime(str(text).strip(), "%Y-%m-%d").date()
    except ValueError:
        raise ValueError(f"{label} must be in YYYY-MM-DD format (example: 2026-10-15).")


def rs(x):
    return f"Rs {x:,.0f}"


# ============================================================================
#  PART 4 : HOTEL SYSTEM (all business logic)
# ============================================================================
SORT_FIELDS = {
    "Room": {"Room No": lambda r: int(r.number), "Price": lambda r: r.price, "Type": lambda r: r.rtype.lower(),
             "Floor": lambda r: r.floor, "Status": lambda r: r.status},
    "Customer": {"Name": lambda c: c.name.lower(), "ID": lambda c: c.cid, "Contact": lambda c: c.contact},
    "Booking": {"Check-in Date": lambda b: b.check_in, "Check-out Date": lambda b: b.check_out,
                "Room No": lambda b: int(b.room_no), "Booking ID": lambda b: b.bid, "Status": lambda b: b.status},
}
COLS = {"Room": ["Room No", "Type", "Price (Rs)", "Floor", "Status"],
        "Customer": ["ID", "Name", "Contact", "CNIC / Passport", "Bookings"],
        "Booking": ["Booking ID", "Customer", "Room", "Check-in", "Check-out", "Status", "Payment"]}
TAGCOL = {"Room": 4, "Customer": None, "Booking": 5}


class HotelSystem:
    def __init__(self):
        self.reset_structures()
        if os.path.exists(DATA_FILE):
            try:
                self.load()
                return
            except Exception:
                self.reset_structures()
        self.seed()

    def reset_structures(self):
        self.rooms = []                       # ARRAY (room master list)
        self.room_bst, self.room_hash = BST(), HashTable()
        self.customers = SinglyLinkedList()   # SINGLY LINKED LIST
        self.cust_bst, self.cust_hash = BST(), HashTable()
        self.bookings = DoublyLinkedList()    # DOUBLY LINKED LIST
        self.book_bst, self.book_hash = BST(), HashTable()
        self.payments = []
        self.waiting = Queue()                # QUEUE
        self.history = Stack()                # STACK
        self.cust_counter = self.book_counter = self.pay_counter = 0

    # ------------------------------------------------------------ raw inserts
    def _insert_room(self, r):
        self.rooms.append(r)
        self.room_bst.insert(int(r.number), r)
        self.room_hash.put(r.number, r)

    def _remove_room_raw(self, key):
        r = self.room_hash.get(key)
        if r:
            self.rooms.remove(r)
            self.room_bst.delete(int(key))
            self.room_hash.remove(key)

    def _insert_customer(self, c):
        self.customers.append(c)
        self.cust_bst.insert(c.cid, c)
        self.cust_hash.put(c.cid, c)

    def _remove_customer_raw(self, cid):
        self.customers.remove(lambda c: c.cid == cid)
        self.cust_bst.delete(cid)
        self.cust_hash.remove(cid)

    def _insert_booking(self, b):
        self.bookings.append(b)
        self.book_bst.insert(b.bid, b)
        self.book_hash.put(b.bid, b)

    def _remove_booking_raw(self, bid):
        b = self.book_hash.get(bid)
        if not b:
            return
        self.bookings.remove(lambda x: x.bid == bid)
        self.book_bst.delete(bid)
        self.book_hash.remove(bid)
        c = self.cust_hash.get(b.cid)
        if c and bid in c.history:
            c.history.remove(bid)
        self.refresh_room_status(b.room_no)

    # ------------------------------------------------------------ rooms
    def _validate_room(self, number, rtype, price, floor):
        number = str(number).strip()
        if not number.isdigit() or int(number) <= 0:
            raise ValueError("Room number must be a positive number (example: 101).")
        if rtype not in [t for t, _ in ROOM_TYPES]:
            raise ValueError("Please select a valid room type.")
        try:
            price = float(str(price).replace(",", ""))
        except ValueError:
            raise ValueError("Price must be a number.")
        if price <= 0:
            raise ValueError("Price must be greater than zero.")
        try:
            floor = int(floor)
        except ValueError:
            raise ValueError("Floor must be a whole number.")
        if floor < 0:
            raise ValueError("Floor cannot be negative.")
        return str(int(number)), rtype, price, floor

    def add_room(self, number, rtype, price, floor):
        key, rtype, price, floor = self._validate_room(number, rtype, price, floor)
        if self.room_hash.get(key) is not None:
            raise ValueError(f"Room {key} already exists (duplicate room number).")
        self._insert_room(Room(key, rtype, price, floor))
        self.history.push((f"Added room {key}", lambda: self._remove_room_raw(key)))

    def update_room(self, number, rtype, price, floor, status):
        key, rtype, price, floor = self._validate_room(number, rtype, price, floor)
        room = self.room_hash.get(key)
        if not room:
            raise ValueError(f"Room {key} not found. Select a room from the table first.")
        if status == "Maintenance":
            if self.active_bookings_for_room(key):
                raise ValueError("Room has active bookings - cannot be put under maintenance.")
            room.status = "Maintenance"
        elif room.status == "Maintenance":
            room.status = "Available"
        room.rtype, room.price, room.floor = rtype, price, floor
        self.refresh_room_status(key)

    def delete_room(self, number):
        key = str(number).strip()
        if not self.room_hash.get(key):
            raise ValueError("Select a room from the table first.")
        if self.active_bookings_for_room(key):
            raise ValueError("This room has active bookings and cannot be deleted.")
        self._remove_room_raw(key)

    def active_bookings_for_room(self, room_no):
        return [b for b in self.bookings if b.room_no == room_no and b.status in ACTIVE]

    def refresh_room_status(self, room_no):
        room = self.room_hash.get(room_no)
        if not room or room.status == "Maintenance":
            return
        act = self.active_bookings_for_room(room_no)
        if any(b.status == "Checked-In" for b in act):
            room.status = "Occupied"
        elif act:
            room.status = "Booked"
        else:
            room.status = "Available"

    # ------------------------------------------------------------ customers
    def _validate_customer(self, name, contact, cnic, ignore=None):
        name, contact, cnic = name.strip(), contact.strip(), cnic.strip()
        if not name or not contact or not cnic:
            raise ValueError("Name, contact and CNIC/passport are all required (incomplete information).")
        if not any(ch.isdigit() for ch in contact):
            raise ValueError("Contact number must contain digits.")
        for c in self.customers:
            if c.cnic.lower() == cnic.lower() and c.cid != ignore:
                raise ValueError("A customer with this CNIC/passport already exists (duplicate ID).")
        return name, contact, cnic

    def add_customer(self, name, contact, cnic):
        name, contact, cnic = self._validate_customer(name, contact, cnic)
        self.cust_counter += 1
        cid = f"C{self.cust_counter:03d}"
        self._insert_customer(Customer(cid, name, contact, cnic))
        self.history.push((f"Registered customer {cid}", lambda: self._remove_customer_raw(cid)))

    def update_customer(self, cid, name, contact, cnic):
        c = self.cust_hash.get(cid)
        if not c:
            raise ValueError("Select a customer from the table first.")
        c.name, c.contact, c.cnic = self._validate_customer(name, contact, cnic, ignore=cid)

    def delete_customer(self, cid):
        c = self.cust_hash.get(cid)
        if not c:
            raise ValueError("Select a customer from the table first.")
        if any(b.cid == cid and b.status in ACTIVE for b in self.bookings):
            raise ValueError("Customer has active bookings and cannot be deleted.")
        self._remove_customer_raw(cid)

    # ------------------------------------------------------------ availability / bookings
    def is_room_free(self, room_no, d_in, d_out, ignore=None):
        for b in self.bookings:
            if b.room_no == room_no and b.status in ACTIVE and b.bid != ignore:
                if d_in < parse_date(b.check_out) and d_out > parse_date(b.check_in):
                    return False
        return True

    def available_rooms(self, cin, cout, rtype=None):
        d_in, d_out = parse_date(cin, "Check-in date"), parse_date(cout, "Check-out date")
        if d_out <= d_in:
            raise ValueError("Check-out date must be after the check-in date.")
        out = []
        for _, r in self.room_bst.inorder():     # BST inorder gives rooms sorted by number
            if r.status == "Maintenance":
                continue
            if rtype and rtype != "Any" and r.rtype != rtype:
                continue
            if self.is_room_free(r.number, d_in, d_out):
                out.append(r)
        return out

    def create_booking(self, cid, room_no, cin, cout):
        cust = self.cust_hash.get(str(cid).strip())
        if not cust:
            raise ValueError("Please select a customer.")
        room_no = str(room_no).strip()
        room = self.room_hash.get(room_no)
        if not room:
            raise ValueError("Please find and select an available room (invalid room number).")
        d_in, d_out = parse_date(cin, "Check-in date"), parse_date(cout, "Check-out date")
        if d_out <= d_in:
            raise ValueError("Check-out date must be after the check-in date.")
        if room.status == "Maintenance":
            raise ValueError(f"Room {room_no} is under maintenance.")
        if not self.is_room_free(room_no, d_in, d_out):
            raise ValueError(f"Room {room_no} is already booked for overlapping dates.")
        self.book_counter += 1
        bid = f"B{self.book_counter:03d}"
        b = Booking(bid, cust.cid, room_no, str(d_in), str(d_out), "Confirmed", room.price)
        self._insert_booking(b)
        cust.history.append(bid)
        self.refresh_room_status(room_no)
        self.history.push((f"Booked {bid} (Room {room_no})", lambda: self._remove_booking_raw(bid)))
        return b

    def _get_booking(self, bid):
        b = self.book_hash.get(bid)
        if not b:
            raise ValueError("Select a booking from the table first.")
        return b

    def cancel_booking(self, bid):
        b = self._get_booking(bid)
        if b.status != "Confirmed":
            raise ValueError("Only 'Confirmed' bookings can be cancelled.")
        b.status = "Cancelled"
        self.refresh_room_status(b.room_no)

        def undo():
            if not self.is_room_free(b.room_no, parse_date(b.check_in), parse_date(b.check_out), ignore=b.bid):
                raise ValueError("Cannot undo: the room was booked by someone else meanwhile.")
            b.status = "Confirmed"
            self.refresh_room_status(b.room_no)
        self.history.push((f"Cancelled {bid}", undo))

    def check_in(self, bid):
        b = self._get_booking(bid)
        if b.status != "Confirmed":
            raise ValueError("Only 'Confirmed' bookings can be checked in.")
        b.status = "Checked-In"
        self.refresh_room_status(b.room_no)

        def undo():
            b.status = "Confirmed"
            self.refresh_room_status(b.room_no)
        self.history.push((f"Check-in {bid}", undo))

    def check_out(self, bid):
        b = self._get_booking(bid)
        if b.status != "Checked-In":
            raise ValueError("Only 'Checked-In' guests can be checked out.")
        b.status = "Checked-Out"
        self.refresh_room_status(b.room_no)

        def undo():
            b.status = "Checked-In"
            self.refresh_room_status(b.room_no)
        self.history.push((f"Check-out {bid}", undo))

    def add_charge(self, bid, desc, amount):
        b = self._get_booking(bid)
        if b.status not in ACTIVE:
            raise ValueError("Extra charges can only be added to active bookings.")
        try:
            amount = float(str(amount).replace(",", ""))
        except ValueError:
            raise ValueError("Charge amount must be a number.")
        if amount <= 0:
            raise ValueError("Charge amount must be greater than zero.")
        entry = [desc or "Other", amount]
        b.charges.append(entry)
        self.history.push((f"Extra charge {rs(amount)} on {bid}", lambda: b.charges.remove(entry)))

    # ------------------------------------------------------------ billing
    def bill(self, bid):
        b = self._get_booking(bid)
        nights = max(1, (parse_date(b.check_out) - parse_date(b.check_in)).days)
        room_charge = nights * b.rate
        extras = sum(a for _, a in b.charges)
        return dict(b=b, nights=nights, rate=b.rate, room_charge=room_charge, extras=extras,
                    total=room_charge + extras, paid=b.paid)

    def pay(self, bid, method):
        b = self._get_booking(bid)
        if b.status != "Checked-Out":
            raise ValueError("Payment is taken at check-out. Please check the guest out first.")
        if b.paid:
            raise ValueError("This booking is already paid.")
        self.pay_counter += 1
        p = Payment(f"P{self.pay_counter:03d}", bid, self.bill(bid)["total"], method, str(date.today()))
        self.payments.append(p)
        b.paid = True

        def undo():
            b.paid = False
            self.payments.remove(p)
        self.history.push((f"Payment {p.pid} for {bid}", undo))
        return p

    def receipt(self, bid):
        d = self.bill(bid)
        b = d["b"]
        cust = self.cust_hash.get(b.cid)
        line = "=" * 44
        out = [line, f"{APP_NAME.upper():^44}", f"{'GUEST BILL / INVOICE':^44}", line,
               f"Booking ID  : {b.bid}", f"Guest       : {cust.name if cust else b.cid} ({b.cid})",
               f"Room        : {b.room_no}", f"Check-in    : {b.check_in}", f"Check-out   : {b.check_out}",
               f"Status      : {b.status}", "-" * 44,
               f"Room charge : {d['nights']} night(s) x {rs(d['rate'])} = {rs(d['room_charge'])}"]
        for desc, amt in b.charges:
            out.append(f"Extra       : {desc:<14} {rs(amt):>14}")
        out += ["-" * 44, f"TOTAL       : {rs(d['total'])}",
                f"PAYMENT     : {'PAID' if b.paid else 'UNPAID'}", line, f"{'Thank you for staying with us!':^44}"]
        return "\n".join(out)

    # ------------------------------------------------------------ waiting list (queue)
    def add_to_waiting(self, cid, rtype, cin, cout):
        if not self.cust_hash.get(str(cid).strip()):
            raise ValueError("Please select a customer.")
        d_in, d_out = parse_date(cin, "Check-in date"), parse_date(cout, "Check-out date")
        if d_out <= d_in:
            raise ValueError("Check-out date must be after the check-in date.")
        self.waiting.enqueue(dict(cid=cid, rtype=rtype or "Any", check_in=str(d_in), check_out=str(d_out)))

    def process_waiting(self):
        if self.waiting.is_empty():
            raise ValueError("The waiting list is empty.")
        w = self.waiting.peek()
        if not self.cust_hash.get(w["cid"]):
            self.waiting.dequeue()
            raise ValueError("That customer no longer exists - removed from the queue.")
        rooms = self.available_rooms(w["check_in"], w["check_out"], w["rtype"])
        if not rooms:
            raise ValueError("Still no room available for the first customer in the queue (FIFO order is kept).")
        self.waiting.dequeue()
        return self.create_booking(w["cid"], rooms[0].number, w["check_in"], w["check_out"])

    # ------------------------------------------------------------ undo (stack)
    def undo_last(self):
        item = self.history.peek()
        if item is None:
            raise ValueError("Nothing to undo - the history stack is empty.")
        desc, fn = item
        fn()                       # may raise ValueError -> item stays on the stack
        self.history.pop()
        return desc

    # ------------------------------------------------------------ search
    def search(self, entity, method, text):
        text = text.strip()
        if not text:
            raise ValueError("Please type a value to search.")
        sorted_note = ""
        t0 = time.perf_counter()
        if method == "Linear Search":
            t = text.lower()
            preds = {
                "Room": lambda r: r.number == t or r.rtype.lower() == t or r.status.lower() == t,
                "Customer": lambda c: c.cid.lower() == t or t in c.name.lower() or c.cnic.lower() == t,
                "Booking": lambda b: b.bid.lower() == t or b.room_no == t or b.cid.lower() == t or b.status.lower() == t,
            }
            src = {"Room": self.rooms, "Customer": list(self.customers), "Booking": list(self.bookings)}[entity]
            res, comps = linear_search(src, preds[entity])
            note = "Scans every record (unsorted data). Time complexity: O(n)"
        else:
            if entity == "Room":
                if not text.isdigit():
                    raise ValueError("Room number must be numeric for this method.")
                key = int(text)
            else:
                key = text.upper()
            if method == "Hash Table":
                table = {"Room": self.room_hash, "Customer": self.cust_hash, "Booking": self.book_hash}[entity]
                obj = table.get(str(key))
                res, comps = ([obj] if obj else []), table.last_probes
                note = "Direct bucket lookup via hash function. Average time complexity: O(1)"
            elif method == "BST Search":
                tree = {"Room": self.room_bst, "Customer": self.cust_bst, "Booking": self.book_bst}[entity]
                obj = tree.search(key)
                res, comps = ([obj] if obj else []), tree.last_steps
                note = f"Walks down the tree (height {tree.height()}). Time complexity: O(log n) average"
            else:  # Binary Search
                kf = {"Room": lambda r: int(r.number), "Customer": lambda c: c.cid, "Booking": lambda b: b.bid}[entity]
                src = {"Room": self.rooms, "Customer": list(self.customers), "Booking": list(self.bookings)}[entity]
                srt, c1, _ = insertion_sort(src, kf)
                obj, comps = binary_search(srt, kf, key)
                res = [obj] if obj else []
                sorted_note = f"Data was sorted first with Insertion Sort ({c1} comparisons); binary search needs sorted data.\n"
                note = "Halves the search range each step. Time complexity: O(log n)"
        micros = (time.perf_counter() - t0) * 1e6
        return dict(results=res, comps=comps, micros=micros, note=sorted_note + note)

    # ------------------------------------------------------------ statistics
    def room_status_counts(self):
        counts = {s: 0 for s in ROOM_STATUSES}
        for r in self.rooms:
            counts[r.status] += 1
        return counts

    def stats(self):
        counts = self.room_status_counts()
        total = len(self.rooms)
        usable = total - counts["Maintenance"]
        revenue = sum(p.amount for p in self.payments)
        pending = sum(self.bill(b.bid)["total"] for b in self.bookings if b.status == "Checked-Out" and not b.paid)
        return dict(total=total, counts=counts, customers=len(self.customers),
                    active=sum(1 for b in self.bookings if b.status in ACTIVE), bookings=len(self.bookings),
                    revenue=revenue, pending=pending,
                    occupancy=(counts["Occupied"] / usable * 100) if usable else 0)

    def row_for(self, entity, o):
        if entity == "Room":
            return (o.number, o.rtype, f"{o.price:,.0f}", o.floor, o.status)
        if entity == "Customer":
            return (o.cid, o.name, o.contact, o.cnic, len(o.history))
        c = self.cust_hash.get(o.cid)
        pay = "-" if o.status == "Cancelled" else ("Paid" if o.paid else "Unpaid")
        return (o.bid, c.name if c else o.cid, o.room_no, o.check_in, o.check_out, o.status, pay)

    # ------------------------------------------------------------ persistence
    def save(self):
        data = dict(rooms=[r.to_dict() for r in self.rooms], customers=[c.to_dict() for c in self.customers],
                    bookings=[b.to_dict() for b in self.bookings], payments=[p.to_dict() for p in self.payments],
                    waiting=self.waiting.to_list(), cust_counter=self.cust_counter,
                    book_counter=self.book_counter, pay_counter=self.pay_counter)
        try:
            with open(DATA_FILE, "w", encoding="utf-8") as f:
                json.dump(data, f, indent=2)
        except OSError:
            pass

    def load(self):
        with open(DATA_FILE, encoding="utf-8") as f:
            d = json.load(f)
        self.reset_structures()
        for r in d["rooms"]:
            self._insert_room(Room(**r))
        for c in d["customers"]:
            self._insert_customer(Customer(**c))
        for b in d["bookings"]:
            self._insert_booking(Booking(**b))
        self.payments = [Payment(**p) for p in d.get("payments", [])]
        for w in d.get("waiting", []):
            self.waiting.enqueue(w)
        self.cust_counter = d.get("cust_counter", 0)
        self.book_counter = d.get("book_counter", 0)
        self.pay_counter = d.get("pay_counter", 0)
        for r in self.rooms:
            self.refresh_room_status(r.number)

    def seed(self):
        """Sample data so the system looks alive on first run."""
        self.reset_structures()
        price = dict(ROOM_TYPES)
        layout = [("101", "Single", 1), ("102", "Single", 1), ("103", "Double", 1), ("104", "Double", 1),
                  ("201", "Double", 2), ("202", "Deluxe", 2), ("203", "Deluxe", 2), ("204", "Deluxe", 2),
                  ("301", "Suite", 3), ("302", "Suite", 3), ("303", "Deluxe", 3), ("304", "Single", 3)]
        for no, t, fl in layout:
            self.add_room(no, t, price[t], fl)
        self.room_hash.get("304").status = "Maintenance"
        people = [("Ali Raza", "0300-1234567", "32403-1111111-1"), ("Ayesha Khan", "0311-2345678", "32403-2222222-2"),
                  ("Bilal Ahmed", "0321-3456789", "32403-3333333-3"), ("Sana Malik", "0333-4567890", "32403-4444444-4")]
        for n, c, i in people:
            self.add_customer(n, c, i)
        td = date.today()
        b1 = self.create_booking("C001", "101", str(td - timedelta(days=1)), str(td + timedelta(days=2)))
        self.check_in(b1.bid)
        self.add_charge(b1.bid, "Room Service", 1500)
        self.create_booking("C002", "202", str(td + timedelta(days=1)), str(td + timedelta(days=4)))
        b3 = self.create_booking("C003", "301", str(td - timedelta(days=4)), str(td - timedelta(days=1)))
        self.check_in(b3.bid)
        self.check_out(b3.bid)
        self.pay(b3.bid, "Cash")
        self.create_booking("C004", "103", str(td), str(td + timedelta(days=2)))
        self.history = Stack()
        self.save()


# ============================================================================
#  PART 5 : GUI HELPERS
# ============================================================================
TAGS = {"Available": "good", "Occupied": "bad", "Booked": "warn", "Maintenance": "muted", "Confirmed": "info",
        "Checked-In": "good", "Checked-Out": "muted", "Cancelled": "bad", "Paid": "good", "Unpaid": "warn"}


class Btn(tk.Label):
    """Flat coloured button with smooth colour-fade on hover (same look on every OS)."""

    def __init__(self, parent, text, command, bg=C["primary"], fg="white", size=10, padx=16, pady=8):
        super().__init__(parent, text=text, bg=bg, fg=fg, font=font(size, True), cursor="hand2", padx=padx, pady=pady)
        self._bg, self._cur, self._job, self._cmd = bg, bg, None, command
        self.bind("<Enter>", lambda e: self._fade(shade(self._bg)))
        self.bind("<Leave>", lambda e: self._fade(self._bg))
        self.bind("<Button-1>", lambda e: self._cmd())

    def _fade(self, target, steps=5):
        if self._job:
            self.after_cancel(self._job)
        start = self._cur

        def step(i):
            self._cur = lerp_color(start, target, i / steps)
            try:
                self.config(bg=self._cur)
            except tk.TclError:
                return
            if i < steps:
                self._job = self.after(16, lambda: step(i + 1))
        step(1)


def card(parent, padx=0, pady=0):
    return tk.Frame(parent, bg=C["card"], highlightbackground=C["border"], highlightthickness=1, padx=padx, pady=pady)


def form_card(parent, title):
    c = card(parent, 18, 16)
    tk.Label(c, text=title, font=font(13, True), bg=C["card"], fg=C["text"]).pack(anchor="w", pady=(0, 8))
    return c


def field(parent, text, var, values=None, width=26):
    tk.Label(parent, text=text, font=font(9, True), bg=C["card"], fg=C["muted"]).pack(anchor="w", pady=(7, 2))
    if values is not None:
        w = ttk.Combobox(parent, textvariable=var, values=values, state="readonly", font=font(10), width=width)
    else:
        w = ttk.Entry(parent, textvariable=var, font=font(10), width=width)
    w.pack(fill="x")
    return w


def make_table(parent, columns, widths=None, height=12):
    frame = tk.Frame(parent, bg=C["card"])
    tree = ttk.Treeview(frame, columns=columns, show="headings", height=min(height, 7), selectmode="browse")
    for i, c in enumerate(columns):
        tree.heading(c, text=c)
        tree.column(c, width=px(widths[i] if widths else 110), anchor="center")
    vsb = ttk.Scrollbar(frame, orient="vertical", command=tree.yview)
    tree.configure(yscrollcommand=vsb.set)
    tree.pack(side="left", fill="both", expand=True)
    vsb.pack(side="right", fill="y")
    tree.tag_configure("odd", background="#f8fafc")
    tree.tag_configure("even", background="#ffffff")
    for name, col in (("good", C["good"]), ("bad", C["bad"]), ("warn", C["warn"]), ("info", C["primary"]),
                      ("muted", "#94a3b8")):
        tree.tag_configure(name, foreground=col)
    return frame, tree


def fill(tree, rows, tag_col=None):
    tree.delete(*tree.get_children())
    for i, row in enumerate(rows):
        tags = ["odd" if i % 2 else "even"]
        if tag_col is not None and row[tag_col] in TAGS:
            tags.append(TAGS[row[tag_col]])
        tree.insert("", "end", values=row, tags=tags)


def set_columns(tree, cols):
    tree.delete(*tree.get_children())
    tree["columns"] = cols
    for c in cols:
        tree.heading(c, text=c)
        tree.column(c, width=px(110), anchor="center", stretch=True)


def selected_first(tree):
    sel = tree.selection()
    return str(tree.item(sel[0], "values")[0]) if sel else ""


class SmoothScroller:
    """Turns one mouse-wheel notch into many tiny scroll steps (smooth, eased scrolling)."""

    def __init__(self):
        self.pending, self.running = {}, set()

    def scroll(self, widget, units):
        self.pending[widget] = self.pending.get(widget, 0) + units
        if widget not in self.running:
            self.running.add(widget)
            self._step(widget)

    def _step(self, w):
        p = self.pending.get(w, 0)
        if p == 0:
            self.running.discard(w)
            return
        n = 1 if abs(p) <= 3 else max(1, abs(p) // 3)       # big jumps first, then ease out
        n = n if p > 0 else -n
        try:
            w.yview_scroll(n, "units")
        except tk.TclError:
            self.running.discard(w)
            self.pending[w] = 0
            return
        self.pending[w] = p - n
        w.after(11, lambda: self._step(w))


SCROLLER = None     # set by App
APP = None          # set by App


def wheel_steps(e):
    if getattr(e, "num", None) == 4:
        return -1
    if getattr(e, "num", None) == 5:
        return 1
    return -1 if e.delta > 0 else 1


def bind_smooth(widget):
    """Smooth wheel scrolling for Treeview / Text; hands over to the page when it cannot scroll further."""
    def handler(e):
        st = wheel_steps(e)
        a, b = widget.yview()
        if (st < 0 and a > 0) or (st > 0 and b < 1):
            SCROLLER.scroll(widget, st * 3)
        else:
            APP.scroll_page(st)
        return "break"
    for ev in ("<MouseWheel>", "<Button-4>", "<Button-5>"):
        widget.bind(ev, handler)


class ScrollWrap(tk.Frame):
    """Every page lives inside this: if the window is small the page scrolls smoothly instead of being cut off."""

    def __init__(self, parent):
        super().__init__(parent, bg=C["bg"])
        self.canvas = tk.Canvas(self, bg=C["bg"], highlightthickness=0, yscrollincrement=14)
        self.vsb = ttk.Scrollbar(self, orient="vertical", command=self.canvas.yview)
        self.canvas.configure(yscrollcommand=self._on_scroll)
        self.canvas.pack(fill="both", expand=True)
        self.body = self.win = None
        self._shown = False

    def attach(self, body):
        self.body = body
        self.win = self.canvas.create_window(0, 0, window=body, anchor="nw")
        self.canvas.bind("<Configure>", self._fit)
        body.bind("<Configure>", self._fit)

    def _fit(self, _=None):
        w, h = self.canvas.winfo_width(), self.canvas.winfo_height()
        need = self.body.winfo_reqheight()
        hh = max(h, need)
        self.canvas.itemconfigure(self.win, width=max(50, w - px(14)), height=hh)
        self.canvas.configure(scrollregion=(0, 0, w, hh))

    def _on_scroll(self, a, b):
        self.vsb.set(a, b)
        if float(a) <= 0 and float(b) >= 1:
            if self._shown:
                self.vsb.place_forget()
                self._shown = False
        elif not self._shown:
            self.vsb.place(relx=1.0, rely=0, relheight=1.0, anchor="ne")
            self._shown = True


def autowrap(label, pad=6):
    """Make a Label re-wrap its text whenever its width changes (responsive text)."""
    label.config(wraplength=px(200))
    label.bind("<Configure>", lambda e: label.config(wraplength=max(60, e.width - pad)))


class Page(tk.Frame):
    def __init__(self, app):
        self.wrap = ScrollWrap(app.container)
        super().__init__(self.wrap.canvas, bg=C["bg"])
        self.wrap.attach(self)
        self.app = app
        self.sys = app.sys
        self.build()

    def build(self):
        pass

    def refresh(self):
        pass

    def play(self):
        """Called when the page is opened (pages may start their own animation)."""

    def customer_values(self):
        return [f"{c.cid} - {c.name}" for c in self.sys.customers]


# ============================================================================
#  PART 6 : PAGES
# ============================================================================
class DashboardPage(Page):
    def build(self):
        self.columnconfigure(0, weight=1)
        self.rowconfigure(3, weight=1)
        self.p, self._job = 1.0, None
        # ---- hero banner (gradient + skyline)
        self.hero = tk.Canvas(self, height=px(104), highlightthickness=0, bg=C["side"])
        self.hero.grid(row=0, column=0, sticky="ew", pady=(0, 14))
        self.hero.bind("<Configure>", lambda e: self.draw_hero())
        # ---- stat cards
        top = tk.Frame(self, bg=C["bg"])
        top.grid(row=1, column=0, sticky="ew")
        self.vals = {}
        specs = [("rooms", "Total Rooms", C["primary"], "🛏"), ("avail", "Available", C["good"], "✅"),
                 ("occ", "Occupied", C["bad"], "🚪"), ("cust", "Customers", C["purple"], "👥"),
                 ("act", "Active Bookings", C["warn"], "📅"), ("rev", "Revenue", C["teal"], "💰")]
        for i, (k, t, col, ic) in enumerate(specs):
            top.columnconfigure(i, weight=1, uniform="s")
            f = card(top)
            f.grid(row=0, column=i, sticky="ew", padx=(0 if i == 0 else 8, 0))
            tk.Frame(f, bg=col, height=5).pack(fill="x")
            tk.Label(f, text=f"{ic}  {t}", font=font(9, True), bg=C["card"], fg=C["muted"]).pack(anchor="w", padx=12, pady=(10, 0))
            v = tk.Label(f, text="0", font=font(18, True), bg=C["card"], fg=col)
            v.pack(anchor="w", padx=12, pady=(0, 12))
            self.vals[k] = v
        # ---- charts
        mid = tk.Frame(self, bg=C["bg"])
        mid.grid(row=2, column=0, sticky="ew", pady=14)
        mid.columnconfigure(0, weight=1, uniform="m")
        mid.columnconfigure(1, weight=1, uniform="m")
        dc = card(mid, 14, 12)
        dc.grid(row=0, column=0, sticky="nsew", padx=(0, 8))
        tk.Label(dc, text="Room Status Overview", font=font(12, True), bg=C["card"], fg=C["text"]).pack(anchor="w")
        self.donut = tk.Canvas(dc, height=px(200), bg=C["card"], highlightthickness=0)
        self.donut.pack(fill="both", expand=True)
        self.donut.bind("<Configure>", lambda e: self.draw_donut())
        bc = card(mid, 14, 12)
        bc.grid(row=0, column=1, sticky="nsew", padx=(8, 0))
        tk.Label(bc, text="Bookings by Room Type", font=font(12, True), bg=C["card"], fg=C["text"]).pack(anchor="w")
        self.bars = tk.Canvas(bc, height=px(200), bg=C["card"], highlightthickness=0)
        self.bars.pack(fill="both", expand=True)
        self.bars.bind("<Configure>", lambda e: self.draw_bars())
        # ---- recent bookings
        bot = card(self, 14, 12)
        bot.grid(row=3, column=0, sticky="nsew")
        tk.Label(bot, text="Recent Bookings  (read backwards through the doubly linked list)", font=font(12, True),
                 bg=C["card"], fg=C["text"]).pack(anchor="w", pady=(0, 8))
        fr, self.tree = make_table(bot, COLS["Booking"], [90, 160, 70, 110, 110, 110, 90], 6)
        fr.pack(fill="both", expand=True)

    # ------------------------------------------------------------ drawing
    def draw_hero(self):
        c = self.hero
        w, h = c.winfo_width(), c.winfo_height()
        if w < 20:
            return
        c.delete("all")
        draw_gradient(c, w, h, "#0f172a", "#1d4ed8")
        x = w - px(26)
        for bw, bh in [(30, 46), (40, 66), (28, 38), (48, 80), (34, 54), (26, 34)]:
            bw, bh = px(bw), px(bh)
            c.create_rectangle(x - bw, h - bh, x, h, fill="#2f55c9", outline="")
            for ry in range(h - bh + px(8), h - px(8), px(14)):
                c.create_rectangle(x - bw + px(6), ry, x - bw + px(11), ry + px(6), fill="#fbbf24", outline="")
            x -= bw + px(7)
        c.create_polygon(w - px(330), px(16), w - px(322), px(34), w - px(302), px(34), w - px(318), px(46),
                         w - px(312), px(66), w - px(330), px(54), w - px(348), px(66), w - px(342), px(46),
                         w - px(358), px(34), w - px(338), px(34), fill="#fbbf24", outline="")
        c.create_text(px(24), h * 0.34, text="Welcome to Layyah Grand Hotel", anchor="w", font=font(19, True), fill="white")
        c.create_rectangle(px(24), h * 0.52, px(72), h * 0.52 + px(3), fill=C["gold"], outline="")
        c.create_text(px(24), h * 0.72, text="Hotel Management & Booking System   •   Powered by Data Structures",
                      anchor="w", font=font(10), fill="#bfdbfe")

    def draw_donut(self):
        c = self.donut
        w, h = c.winfo_width(), c.winfo_height()
        if w < 40 or h < 40:
            return
        c.delete("all")
        s, p = self.sys.stats(), self.p
        cols = {"Available": C["good"], "Booked": C["warn"], "Occupied": C["bad"], "Maintenance": "#94a3b8"}
        r = min(h * 0.36, w * 0.22)
        cx, cy, lw = w * 0.28, h / 2, r * 0.40
        box = (cx - r, cy - r, cx + r, cy + r)
        c.create_oval(*box, outline="#eef2f7", width=lw)
        total, start = s["total"], 90
        for status, n in s["counts"].items():
            if n and total:
                ext = -360 * n / total * p
                c.create_arc(*box, start=start, extent=max(-359.9, ext), style="arc", width=lw, outline=cols[status])
                start += ext
        c.create_text(cx, cy - px(8), text=f"{s['occupancy'] * p:.0f}%", font=font(18, True), fill=C["text"])
        c.create_text(cx, cy + px(14), text="occupied", font=font(9), fill=C["muted"])
        lx, y = cx + r + lw / 2 + px(34), cy - px(48)
        for status in ROOM_STATUSES:
            c.create_oval(lx, y, lx + px(14), y + px(14), fill=cols[status], outline="")
            c.create_text(lx + px(24), y + px(7), text=f"{status}:  {s['counts'][status]}", anchor="w",
                          font=font(10), fill=C["text"])
            y += px(32)

    def draw_bars(self):
        c = self.bars
        w, h = c.winfo_width(), c.winfo_height()
        if w < 60 or h < 60:
            return
        c.delete("all")
        names = [t for t, _ in ROOM_TYPES]
        counts = [0] * len(names)                                  # array of counters
        for b in self.sys.bookings:
            r = self.sys.room_hash.get(b.room_no)
            if b.status != "Cancelled" and r and r.rtype in names:
                counts[names.index(r.rtype)] += 1
        mx = max(counts + [1])
        colors = [C["primary"], C["teal"], C["purple"], C["gold"]]
        base, top = h - px(30), px(24)
        for k in range(5):                                         # light grid lines
            y = base - (base - top) * k / 4
            c.create_line(px(16), y, w - px(10), y, fill="#eef2f7")
        slot = (w - px(40)) / len(names)
        for i, n in enumerate(counts):
            bw = slot * 0.5
            x0 = px(24) + i * slot + (slot - bw) / 2
            bh = (base - top) * n / mx * self.p
            c.create_rectangle(x0, base - bh, x0 + bw, base, fill=colors[i % 4], outline="")
            c.create_text(x0 + bw / 2, base - bh - px(10), text=str(int(round(n * self.p))), font=font(10, True), fill=C["text"])
            c.create_text(x0 + bw / 2, base + px(14), text=names[i], font=font(10), fill=C["muted"])

    # ------------------------------------------------------------ data
    def update_view(self, table=True):
        s, p = self.sys.stats(), self.p
        self.vals["rooms"].config(text=str(int(s["total"] * p)))
        self.vals["avail"].config(text=str(int(s["counts"]["Available"] * p)))
        self.vals["occ"].config(text=str(int(s["counts"]["Occupied"] * p)))
        self.vals["cust"].config(text=str(int(s["customers"] * p)))
        self.vals["act"].config(text=str(int(s["active"] * p)))
        self.vals["rev"].config(text=rs(s["revenue"] * p))
        self.draw_donut()
        self.draw_bars()
        if table:
            rows = []
            for b in self.sys.bookings.reverse():
                rows.append(self.sys.row_for("Booking", b))
                if len(rows) == 6:
                    break
            fill(self.tree, rows, 5)

    def refresh(self):
        if self._job:
            self.after_cancel(self._job)
            self._job = None
        self.p = 1.0
        self.update_view()

    def play(self):
        """Count-up numbers + growing donut/bars every time the dashboard opens."""
        if self._job:
            self.after_cancel(self._job)
        steps = 24

        def frame(i):
            t = i / steps
            self.p = 1 - (1 - t) ** 3
            self.update_view(table=False)
            if i < steps:
                self._job = self.after(18, lambda: frame(i + 1))
            else:
                self._job = None
        frame(0)


class RoomsPage(Page):
    def build(self):
        self.columnconfigure(1, weight=1)
        self.rowconfigure(0, weight=1)
        f = form_card(self, "Room Details")
        f.grid(row=0, column=0, sticky="ns", padx=(0, 14))
        self.v_no, self.v_type = tk.StringVar(), tk.StringVar(value=ROOM_TYPES[0][0])
        self.v_price, self.v_floor, self.v_status = tk.StringVar(), tk.StringVar(value="1"), tk.StringVar(value="Available")
        field(f, "Room Number", self.v_no)
        cb = field(f, "Room Type (from array of categories)", self.v_type, [t for t, _ in ROOM_TYPES])
        cb.bind("<<ComboboxSelected>>", self.on_type)
        field(f, "Price per Night (Rs)", self.v_price)
        field(f, "Floor", self.v_floor)
        field(f, "Status", self.v_status, ["Available", "Maintenance"])
        Btn(f, "➕  Add Room", lambda: self.app.act(lambda: self.sys.add_room(self.v_no.get(), self.v_type.get(), self.v_price.get(), self.v_floor.get()), "Room added successfully."), C["good"]).pack(fill="x", pady=(16, 4))
        Btn(f, "✏️  Update Room", lambda: self.app.act(lambda: self.sys.update_room(self.v_no.get(), self.v_type.get(), self.v_price.get(), self.v_floor.get(), self.v_status.get()), "Room updated."), C["primary"]).pack(fill="x", pady=4)
        Btn(f, "🗑  Delete Room", self.delete, C["bad"]).pack(fill="x", pady=4)
        Btn(f, "Clear Form", self.clear, "#64748b").pack(fill="x", pady=4)
        self.on_type()
        r = card(self, 14, 12)
        r.grid(row=0, column=1, sticky="nsew")
        top = tk.Frame(r, bg=C["card"])
        top.pack(fill="x", pady=(0, 10))
        tk.Label(top, text="All Rooms  (listed with BST in-order traversal)", font=font(12, True), bg=C["card"], fg=C["text"]).pack(side="left")
        Btn(top, "Show All", self.refresh, "#64748b", pady=5, padx=10).pack(side="right")
        Btn(top, "Find (Hash)", self.find, C["primary"], pady=5, padx=10).pack(side="right", padx=6)
        self.v_q = tk.StringVar()
        ttk.Entry(top, textvariable=self.v_q, width=10).pack(side="right")
        fr, self.tree = make_table(r, COLS["Room"], [90, 120, 120, 80, 120], 16)
        fr.pack(fill="both", expand=True)
        self.tree.bind("<<TreeviewSelect>>", self.on_select)

    def on_type(self, _=None):
        self.v_price.set(str(dict(ROOM_TYPES).get(self.v_type.get(), "")))

    def on_select(self, _=None):
        room = self.sys.room_hash.get(selected_first(self.tree))
        if room:
            self.v_no.set(room.number)
            self.v_type.set(room.rtype)
            self.v_price.set(f"{room.price:.0f}")
            self.v_floor.set(str(room.floor))
            self.v_status.set("Maintenance" if room.status == "Maintenance" else "Available")

    def clear(self):
        self.v_no.set("")
        self.v_floor.set("1")
        self.v_status.set("Available")
        self.on_type()

    def delete(self):
        if messagebox.askyesno("Confirm", f"Delete room {self.v_no.get()}?"):
            self.app.act(lambda: self.sys.delete_room(self.v_no.get()), "Room deleted.")
            self.clear()

    def find(self):
        key = self.v_q.get().strip()
        room = self.sys.room_hash.get(key)
        if room:
            fill(self.tree, [self.sys.row_for("Room", room)], 4)
            self.app.notify(f"Found room {key} using hash table ({self.sys.room_hash.last_probes} probe).")
        else:
            self.app.notify(f"Room '{key}' not found.", "bad")

    def refresh(self):
        fill(self.tree, [self.sys.row_for("Room", r) for _, r in self.sys.room_bst.inorder()], 4)


class CustomersPage(Page):
    def build(self):
        self.columnconfigure(1, weight=1)
        self.rowconfigure(0, weight=1)
        f = form_card(self, "Customer Details")
        f.grid(row=0, column=0, sticky="ns", padx=(0, 14))
        self.v_id, self.v_name, self.v_contact, self.v_cnic = tk.StringVar(), tk.StringVar(), tk.StringVar(), tk.StringVar()
        tk.Label(f, textvariable=self.v_id, font=font(10, True), bg=C["card"], fg=C["primary"]).pack(anchor="w")
        field(f, "Full Name", self.v_name)
        field(f, "Contact Number", self.v_contact)
        field(f, "CNIC / Passport Reference", self.v_cnic)
        Btn(f, "➕  Register Customer", lambda: self.app.act(lambda: self.sys.add_customer(self.v_name.get(), self.v_contact.get(), self.v_cnic.get()), "Customer registered."), C["good"]).pack(fill="x", pady=(16, 4))
        Btn(f, "✏️  Update Customer", lambda: self.app.act(lambda: self.sys.update_customer(self.v_id.get().replace("Selected: ", ""), self.v_name.get(), self.v_contact.get(), self.v_cnic.get()), "Customer updated."), C["primary"]).pack(fill="x", pady=4)
        Btn(f, "🗑  Delete Customer", self.delete, C["bad"]).pack(fill="x", pady=4)
        Btn(f, "Clear Form", self.clear, "#64748b").pack(fill="x", pady=4)
        r = card(self, 14, 12)
        r.grid(row=0, column=1, sticky="nsew")
        top = tk.Frame(r, bg=C["card"])
        top.pack(fill="x", pady=(0, 10))
        tk.Label(top, text="Customer Records  (singly linked list)", font=font(12, True), bg=C["card"], fg=C["text"]).pack(side="left")
        Btn(top, "Show All", self.refresh, "#64748b", pady=5, padx=10).pack(side="right")
        Btn(top, "Search", self.search, C["primary"], pady=5, padx=10).pack(side="right", padx=6)
        self.v_q = tk.StringVar()
        ttk.Entry(top, textvariable=self.v_q, width=16).pack(side="right")
        fr, self.tree = make_table(r, COLS["Customer"], [70, 160, 130, 150, 80], 16)
        fr.pack(fill="both", expand=True)
        self.tree.bind("<<TreeviewSelect>>", self.on_select)

    def on_select(self, _=None):
        c = self.sys.cust_hash.get(selected_first(self.tree))
        if c:
            self.v_id.set(f"Selected: {c.cid}")
            self.v_name.set(c.name)
            self.v_contact.set(c.contact)
            self.v_cnic.set(c.cnic)

    def clear(self):
        for v in (self.v_id, self.v_name, self.v_contact, self.v_cnic):
            v.set("")

    def delete(self):
        cid = self.v_id.get().replace("Selected: ", "")
        if messagebox.askyesno("Confirm", f"Delete customer {cid}?"):
            self.app.act(lambda: self.sys.delete_customer(cid), "Customer deleted.")
            self.clear()

    def search(self):
        q = self.v_q.get().strip()
        c = self.sys.cust_hash.get(q.upper())
        if c:
            fill(self.tree, [self.sys.row_for("Customer", c)])
            self.app.notify(f"Found {c.cid} by hash lookup.")
            return
        res, n = linear_search(list(self.sys.customers), lambda x: q.lower() in x.name.lower() or q == x.cnic)
        fill(self.tree, [self.sys.row_for("Customer", x) for x in res])
        self.app.notify(f"Linear search over {n} customers: {len(res)} match(es).")

    def refresh(self):
        fill(self.tree, [self.sys.row_for("Customer", c) for c in self.sys.customers])


class BookingsPage(Page):
    def build(self):
        self.columnconfigure(1, weight=1)
        self.rowconfigure(0, weight=1)
        f = form_card(self, "New Booking")
        f.grid(row=0, column=0, sticky="ns", padx=(0, 14))
        td = date.today()
        self.v_cust, self.v_in = tk.StringVar(), tk.StringVar(value=str(td))
        self.v_out, self.v_nights = tk.StringVar(value=str(td + timedelta(days=1))), tk.StringVar(value="1")
        self.v_type, self.v_room = tk.StringVar(value="Any"), tk.StringVar()
        self.cb_cust = field(f, "Customer", self.v_cust, [])
        field(f, "Check-in (YYYY-MM-DD)", self.v_in)
        field(f, "Check-out (YYYY-MM-DD)", self.v_out)
        tk.Label(f, text="Nights (auto-sets check-out)", font=font(9, True), bg=C["card"], fg=C["muted"]).pack(anchor="w", pady=(7, 2))
        ttk.Spinbox(f, from_=1, to=60, textvariable=self.v_nights, width=6, command=self.on_nights).pack(anchor="w")
        field(f, "Room Type", self.v_type, ["Any"] + [t for t, _ in ROOM_TYPES])
        Btn(f, "🔍  Find Available Rooms", self.find, C["primary"]).pack(fill="x", pady=(12, 4))
        self.cb_room = field(f, "Available Room", self.v_room, [])
        Btn(f, "✅  Confirm Booking", self.book, C["good"]).pack(fill="x", pady=(12, 4))
        Btn(f, "⏳  Add to Waiting List", self.wait, C["warn"]).pack(fill="x", pady=4)
        r = card(self, 14, 12)
        r.grid(row=0, column=1, sticky="nsew")
        top = tk.Frame(r, bg=C["card"])
        top.pack(fill="x", pady=(0, 10))
        tk.Label(top, text="Booking Records  (doubly linked list)", font=font(12, True), bg=C["card"], fg=C["text"]).pack(side="left")
        Btn(top, "Cancel Selected Booking", self.cancel, C["bad"], pady=5, padx=10).pack(side="right")
        fr, self.tree = make_table(r, COLS["Booking"], [80, 140, 60, 100, 100, 100, 80], 16)
        fr.pack(fill="both", expand=True)

    def on_nights(self):
        try:
            self.v_out.set(str(parse_date(self.v_in.get()) + timedelta(days=int(self.v_nights.get()))))
        except ValueError:
            pass

    def cid(self):
        return self.v_cust.get().split(" - ")[0].strip()

    def find(self):
        try:
            rooms = self.sys.available_rooms(self.v_in.get(), self.v_out.get(), self.v_type.get())
        except ValueError as e:
            messagebox.showerror("Cannot search", str(e))
            return
        vals = [f"{r.number} - {r.rtype} ({rs(r.price)}/night, floor {r.floor})" for r in rooms]
        self.cb_room["values"] = vals
        self.v_room.set(vals[0] if vals else "")
        if vals:
            self.app.notify(f"{len(vals)} room(s) available for these dates.")
        else:
            self.app.notify("No room available - you can add the customer to the waiting list.", "warn")

    def book(self):
        room = self.v_room.get().split(" - ")[0].strip()
        ok, b = self.app.act(lambda: self.sys.create_booking(self.cid(), room, self.v_in.get(), self.v_out.get()),
                             lambda b: f"Booking {b.bid} confirmed for room {b.room_no}.")
        if ok:
            self.v_room.set("")
            self.cb_room["values"] = []

    def wait(self):
        self.app.act(lambda: self.sys.add_to_waiting(self.cid(), self.v_type.get(), self.v_in.get(), self.v_out.get()),
                     "Customer added to the waiting queue.")

    def cancel(self):
        bid = selected_first(self.tree)
        self.app.act(lambda: self.sys.cancel_booking(bid), f"Booking {bid} cancelled.")

    def refresh(self):
        vals = self.customer_values()
        self.cb_cust["values"] = vals
        fill(self.tree, [self.sys.row_for("Booking", b) for b in self.sys.bookings], 5)


class CheckPage(Page):
    def build(self):
        self.columnconfigure(0, weight=1)
        self.rowconfigure(1, weight=1)
        bar = card(self, 14, 12)
        bar.grid(row=0, column=0, sticky="ew", pady=(0, 14))
        Btn(bar, "🔑  Check-In Selected", lambda: self.do(self.sys.check_in, "Guest checked in."), C["good"]).pack(side="left")
        Btn(bar, "🚪  Check-Out Selected", lambda: self.do(self.sys.check_out, "Guest checked out. Go to Billing to take payment."), C["bad"]).pack(side="left", padx=10)
        self.v_desc, self.v_amt = tk.StringVar(value="Room Service"), tk.StringVar()
        Btn(bar, "➕ Add Charge", self.charge, C["warn"]).pack(side="right")
        ttk.Entry(bar, textvariable=self.v_amt, width=9).pack(side="right", padx=8)
        ttk.Combobox(bar, textvariable=self.v_desc, state="readonly", width=14,
                     values=["Room Service", "Laundry", "Restaurant", "Mini Bar", "Other"]).pack(side="right")
        tk.Label(bar, text="Extra charge:", font=font(9, True), bg=C["card"], fg=C["muted"]).pack(side="right", padx=8)
        r = card(self, 14, 12)
        r.grid(row=1, column=0, sticky="nsew")
        tk.Label(r, text="Arrivals & In-house Guests (active bookings)", font=font(12, True), bg=C["card"], fg=C["text"]).pack(anchor="w", pady=(0, 8))
        fr, self.tree = make_table(r, COLS["Booking"], [90, 170, 70, 110, 110, 110, 90], 16)
        fr.pack(fill="both", expand=True)

    def do(self, fn, msg):
        bid = selected_first(self.tree)
        self.app.act(lambda: fn(bid), msg)

    def charge(self):
        bid = selected_first(self.tree)
        self.app.act(lambda: self.sys.add_charge(bid, self.v_desc.get(), self.v_amt.get()), "Extra charge added to the bill.")
        self.v_amt.set("")

    def refresh(self):
        fill(self.tree, [self.sys.row_for("Booking", b) for b in self.sys.bookings if b.status in ACTIVE], 5)


class BillingPage(Page):
    def build(self):
        self.columnconfigure(0, weight=3)
        self.columnconfigure(1, weight=2)
        self.rowconfigure(0, weight=1)
        r = card(self, 14, 12)
        r.grid(row=0, column=0, sticky="nsew", padx=(0, 14))
        tk.Label(r, text="Bills", font=font(12, True), bg=C["card"], fg=C["text"]).pack(anchor="w", pady=(0, 8))
        cols = ["Booking", "Guest", "Room", "Nights", "Room Charges", "Extras", "Total", "Payment"]
        fr, self.tree = make_table(r, cols, [70, 130, 55, 60, 100, 80, 100, 80], 16)
        fr.pack(fill="both", expand=True)
        self.tree.bind("<<TreeviewSelect>>", self.show_bill)
        f = form_card(self, "Bill Summary")
        f.grid(row=0, column=1, sticky="nsew")
        self.txt = tk.Text(f, font=("Consolas", 10), bg="#fffbeb", fg=C["text"], relief="flat", height=12, width=40, padx=10, pady=10)
        self.txt.pack(fill="both", expand=True)
        self.v_method = tk.StringVar(value="Cash")
        row = tk.Frame(f, bg=C["card"])
        row.pack(fill="x", pady=(10, 0))
        ttk.Combobox(row, textvariable=self.v_method, values=["Cash", "Card", "Online"], state="readonly", width=8).pack(side="left")
        Btn(row, "💵 Mark as Paid", self.pay, C["good"], pady=6).pack(side="left", padx=8)
        Btn(row, "💾 Save Bill", self.save_bill, C["primary"], pady=6).pack(side="left")

    def show_bill(self, _=None):
        bid = selected_first(self.tree)
        self.txt.config(state="normal")
        self.txt.delete("1.0", "end")
        if self.sys.book_hash.get(bid):
            self.txt.insert("1.0", self.sys.receipt(bid))
        self.txt.config(state="disabled")

    def pay(self):
        bid = selected_first(self.tree)
        self.app.act(lambda: self.sys.pay(bid, self.v_method.get()), lambda p: f"Payment {p.pid} of {rs(p.amount)} received.")
        self.show_bill()

    def save_bill(self):
        bid = selected_first(self.tree)
        if not self.sys.book_hash.get(bid):
            messagebox.showinfo("Save Bill", "Select a booking first.")
            return
        path = filedialog.asksaveasfilename(defaultextension=".txt", initialfile=f"bill_{bid}.txt", filetypes=[("Text", "*.txt")])
        if path:
            with open(path, "w", encoding="utf-8") as fh:
                fh.write(self.sys.receipt(bid))
            self.app.notify("Bill saved.")

    def refresh(self):
        rows = []
        for b in self.sys.bookings:
            if b.status == "Cancelled":
                continue
            d = self.sys.bill(b.bid)
            c = self.sys.cust_hash.get(b.cid)
            rows.append((b.bid, c.name if c else b.cid, b.room_no, d["nights"], f"{d['room_charge']:,.0f}",
                         f"{d['extras']:,.0f}", f"{d['total']:,.0f}", "Paid" if b.paid else "Unpaid"))
        fill(self.tree, rows, 7)
        self.show_bill()


class SearchPage(Page):
    def build(self):
        self.columnconfigure(0, weight=1)
        self.rowconfigure(2, weight=1)
        bar = card(self, 14, 12)
        bar.grid(row=0, column=0, sticky="ew")
        self.v_ent, self.v_meth, self.v_q = tk.StringVar(value="Room"), tk.StringVar(value="Hash Table"), tk.StringVar()
        for lbl, var, vals, w in (("Search in", self.v_ent, ["Room", "Customer", "Booking"], 10),
                                  ("Method", self.v_meth, ["Hash Table", "BST Search", "Linear Search", "Binary Search"], 14)):
            tk.Label(bar, text=lbl, font=font(9, True), bg=C["card"], fg=C["muted"]).pack(side="left", padx=(0, 6))
            ttk.Combobox(bar, textvariable=var, values=vals, state="readonly", width=w).pack(side="left", padx=(0, 16))
        tk.Label(bar, text="Value (room no / ID / name)", font=font(9, True), bg=C["card"], fg=C["muted"]).pack(side="left", padx=(0, 6))
        e = ttk.Entry(bar, textvariable=self.v_q, width=18)
        e.pack(side="left")
        e.bind("<Return>", lambda _: self.run())
        Btn(bar, "🔍 Search", self.run, C["primary"], pady=6).pack(side="left", padx=14)
        self.info = tk.Label(self, text="Choose a method and search. Comparisons and time are shown here to compare algorithms.",
                             font=font(10), bg="#eff6ff", fg=C["text"], justify="left", anchor="w", padx=14, pady=10, wraplength=900)
        self.info.grid(row=1, column=0, sticky="ew", pady=12)
        r = card(self, 14, 12)
        r.grid(row=2, column=0, sticky="nsew")
        fr, self.tree = make_table(r, COLS["Room"], None, 14)
        fr.pack(fill="both", expand=True)

    def run(self):
        ent = self.v_ent.get()
        try:
            res = self.sys.search(ent, self.v_meth.get(), self.v_q.get())
        except ValueError as e:
            messagebox.showerror("Search", str(e))
            return
        set_columns(self.tree, COLS[ent])
        fill(self.tree, [self.sys.row_for(ent, o) for o in res["results"]], TAGCOL[ent])
        self.info.config(text=f"Method: {self.v_meth.get()}   |   Matches: {len(res['results'])}   |   "
                              f"Comparisons: {res['comps']}   |   Time: {res['micros']:.1f} µs\n{res['note']}")

    def refresh(self):
        pass


class SortPage(Page):
    def build(self):
        self.columnconfigure(0, weight=1)
        self.rowconfigure(2, weight=1)
        bar = card(self, 14, 12)
        bar.grid(row=0, column=0, sticky="ew")
        self.v_ent, self.v_field = tk.StringVar(value="Room"), tk.StringVar(value="Room No")
        self.v_algo, self.v_order = tk.StringVar(value="Bubble Sort"), tk.StringVar(value="Ascending")
        cb = None
        for lbl, var, vals, w in (("Sort", self.v_ent, ["Room", "Customer", "Booking"], 10), ("By", self.v_field, list(SORT_FIELDS["Room"]), 14),
                                  ("Algorithm", self.v_algo, ["Bubble Sort", "Selection Sort", "Insertion Sort"], 14),
                                  ("Order", self.v_order, ["Ascending", "Descending"], 11)):
            tk.Label(bar, text=lbl, font=font(9, True), bg=C["card"], fg=C["muted"]).pack(side="left", padx=(0, 6))
            c = ttk.Combobox(bar, textvariable=var, values=vals, state="readonly", width=w)
            c.pack(side="left", padx=(0, 14))
            if lbl == "Sort":
                c.bind("<<ComboboxSelected>>", self.on_entity)
            if lbl == "By":
                self.cb_field = c
        Btn(bar, "⇅ Sort", self.run, C["primary"], pady=6).pack(side="left")
        self.info = tk.Label(self, text="Pick what to sort and which algorithm to use. Comparisons and swaps are counted.",
                             font=font(10), bg="#eff6ff", fg=C["text"], justify="left", anchor="w", padx=14, pady=10, wraplength=900)
        self.info.grid(row=1, column=0, sticky="ew", pady=12)
        r = card(self, 14, 12)
        r.grid(row=2, column=0, sticky="nsew")
        fr, self.tree = make_table(r, COLS["Room"], None, 14)
        fr.pack(fill="both", expand=True)

    def on_entity(self, _=None):
        fields = list(SORT_FIELDS[self.v_ent.get()])
        self.cb_field["values"] = fields
        self.v_field.set(fields[0])

    def run(self):
        ent = self.v_ent.get()
        src = {"Room": list(self.sys.rooms), "Customer": list(self.sys.customers), "Booking": list(self.sys.bookings)}[ent]
        if not src:
            messagebox.showinfo("Sort", f"There are no {ent.lower()} records to sort.")
            return
        key = SORT_FIELDS[ent][self.v_field.get()]
        algo = {"Bubble Sort": bubble_sort, "Selection Sort": selection_sort, "Insertion Sort": insertion_sort}[self.v_algo.get()]
        cx = {"Bubble Sort": "O(n²) average/worst, O(n) best case (already sorted)",
              "Selection Sort": "O(n²) in every case", "Insertion Sort": "O(n²) worst, O(n) best case"}[self.v_algo.get()]
        t0 = time.perf_counter()
        out, comps, swaps = algo(src, key, self.v_order.get() == "Descending")
        micros = (time.perf_counter() - t0) * 1e6
        set_columns(self.tree, COLS[ent])
        fill(self.tree, [self.sys.row_for(ent, o) for o in out], TAGCOL[ent])
        self.info.config(text=f"{self.v_algo.get()} on {len(src)} records by {self.v_field.get()}   |   Comparisons: {comps}   |   "
                              f"Swaps/shifts: {swaps}   |   Time: {micros:.1f} µs\nTime complexity: {cx}")

    def refresh(self):
        pass


class ReportsPage(Page):
    REPORTS = ["Available Rooms (today)", "Occupied Rooms", "All Bookings", "Customer Records", "Revenue & Payments"]

    def build(self):
        self.columnconfigure(0, weight=1)
        self.rowconfigure(2, weight=1)
        bar = card(self, 14, 12)
        bar.grid(row=0, column=0, sticky="ew")
        self.v_rep = tk.StringVar(value=self.REPORTS[0])
        tk.Label(bar, text="Report", font=font(9, True), bg=C["card"], fg=C["muted"]).pack(side="left", padx=(0, 6))
        cb = ttk.Combobox(bar, textvariable=self.v_rep, values=self.REPORTS, state="readonly", width=26)
        cb.pack(side="left")
        cb.bind("<<ComboboxSelected>>", lambda _: self.refresh())
        Btn(bar, "📄 Export CSV", self.export, C["teal"], pady=6).pack(side="right")
        self.summary = tk.Label(self, text="", font=font(10, True), bg="#ecfdf5", fg=C["text"], justify="left", anchor="w", padx=14, pady=10)
        self.summary.grid(row=1, column=0, sticky="ew", pady=12)
        r = card(self, 14, 12)
        r.grid(row=2, column=0, sticky="nsew")
        fr, self.tree = make_table(r, COLS["Room"], None, 14)
        fr.pack(fill="both", expand=True)
        self.cols, self.rows = [], []

    def refresh(self):
        s = self.sys.stats()
        self.summary.config(text=f"Rooms: {s['total']}   |   Occupancy: {s['occupancy']:.0f}%   |   Customers: {s['customers']}   |   "
                                 f"Bookings: {s['bookings']}   |   Revenue collected: {rs(s['revenue'])}   |   Pending dues: {rs(s['pending'])}")
        rep, td = self.v_rep.get(), date.today()
        tag = None
        if rep.startswith("Available"):
            self.cols = COLS["Room"]
            self.rows = [self.sys.row_for("Room", r) for r in self.sys.available_rooms(str(td), str(td + timedelta(days=1)))]
            tag = 4
        elif rep.startswith("Occupied"):
            self.cols = COLS["Room"]
            self.rows = [self.sys.row_for("Room", r) for _, r in self.sys.room_bst.inorder() if r.status == "Occupied"]
            tag = 4
        elif rep.startswith("All"):
            self.cols = COLS["Booking"]
            self.rows = [self.sys.row_for("Booking", b) for b in self.sys.bookings]
            tag = 5
        elif rep.startswith("Customer"):
            self.cols = COLS["Customer"]
            self.rows = [self.sys.row_for("Customer", c) for c in self.sys.customers]
        else:
            self.cols = ["Payment ID", "Booking", "Guest", "Amount (Rs)", "Method", "Date"]
            self.rows = []
            for p in self.sys.payments:
                b = self.sys.book_hash.get(p.bid)
                c = self.sys.cust_hash.get(b.cid) if b else None
                self.rows.append((p.pid, p.bid, c.name if c else "-", f"{p.amount:,.0f}", p.method, p.paid_on))
        set_columns(self.tree, self.cols)
        fill(self.tree, self.rows, tag)

    def export(self):
        path = filedialog.asksaveasfilename(defaultextension=".csv", initialfile="hotel_report.csv", filetypes=[("CSV", "*.csv")])
        if path:
            with open(path, "w", newline="", encoding="utf-8") as fh:
                w = csv.writer(fh)
                w.writerow(self.cols)
                w.writerows(self.rows)
            self.app.notify("Report exported.")


class WaitingPage(Page):
    def build(self):
        self.columnconfigure(1, weight=1)
        self.rowconfigure(0, weight=1)
        f = form_card(self, "Waiting List (Queue)")
        f.grid(row=0, column=0, sticky="ns", padx=(0, 14))
        td = date.today()
        self.v_cust, self.v_type = tk.StringVar(), tk.StringVar(value="Any")
        self.v_in, self.v_out = tk.StringVar(value=str(td)), tk.StringVar(value=str(td + timedelta(days=1)))
        self.cb_cust = field(f, "Customer", self.v_cust, [])
        field(f, "Room Type", self.v_type, ["Any"] + [t for t, _ in ROOM_TYPES])
        field(f, "Check-in (YYYY-MM-DD)", self.v_in)
        field(f, "Check-out (YYYY-MM-DD)", self.v_out)
        Btn(f, "➕  Enqueue Customer", self.enqueue, C["warn"]).pack(fill="x", pady=(16, 4))
        Btn(f, "▶  Process Next (Dequeue)", lambda: self.app.act(self.sys.process_waiting, lambda b: f"Booking {b.bid} created for room {b.room_no} from the waiting list."), C["good"]).pack(fill="x", pady=4)
        right = tk.Frame(self, bg=C["bg"])
        right.grid(row=0, column=1, sticky="nsew")
        right.columnconfigure(0, weight=1)
        right.rowconfigure(0, weight=1)
        right.rowconfigure(1, weight=1)
        q = card(right, 14, 12)
        q.grid(row=0, column=0, sticky="nsew", pady=(0, 14))
        self.lbl_front = tk.Label(q, text="", font=font(12, True), bg=C["card"], fg=C["text"])
        self.lbl_front.pack(anchor="w", pady=(0, 8))
        fr, self.qtree = make_table(q, ["Position", "Customer", "Room Type", "Check-in", "Check-out"], [70, 180, 100, 110, 110], 5)
        fr.pack(fill="both", expand=True)
        s = card(right, 14, 12)
        s.grid(row=1, column=0, sticky="nsew")
        top = tk.Frame(s, bg=C["card"])
        top.pack(fill="x", pady=(0, 8))
        self.lbl_top = tk.Label(top, text="", font=font(12, True), bg=C["card"], fg=C["text"])
        self.lbl_top.pack(side="left")
        Btn(top, "↩ Undo Last Action (Pop)", lambda: self.app.act(self.sys.undo_last, lambda d: f"Undone: {d}"), C["bad"], pady=5, padx=10).pack(side="right")
        fr2, self.stree = make_table(s, ["Depth", "Action (most recent first)"], [70, 420], 5)
        fr2.pack(fill="both", expand=True)

    def enqueue(self):
        cid = self.v_cust.get().split(" - ")[0].strip()
        self.app.act(lambda: self.sys.add_to_waiting(cid, self.v_type.get(), self.v_in.get(), self.v_out.get()), "Added to waiting queue.")

    def refresh(self):
        self.cb_cust["values"] = self.customer_values()
        items = self.sys.waiting.to_list()
        rows = []
        for i, w in enumerate(items, 1):
            c = self.sys.cust_hash.get(w["cid"])
            rows.append((i, c.name if c else w["cid"], w["rtype"], w["check_in"], w["check_out"]))
        fill(self.qtree, rows)
        if items:
            c = self.sys.cust_hash.get(items[0]["cid"])
            self.lbl_front.config(text=f"Waiting Queue (FIFO)  -  front: {c.name if c else items[0]['cid']}")
        else:
            self.lbl_front.config(text="Waiting Queue (FIFO)  -  empty")
        hist = list(reversed(self.sys.history.items))
        fill(self.stree, [(len(hist) - i, d) for i, (d, _) in enumerate(hist)])
        self.lbl_top.config(text=f"History Stack (LIFO)  -  {len(hist)} action(s)")


class LabPage(Page):
    VIEWS = ["Arrays (room types & status)", "Singly Linked List (customers)", "Doubly Linked List (bookings)",
             "Stack (history)", "Queue (waiting list)", "BST - Rooms (traversals)", "BST - Customers",
             "Hash Table - Rooms", "Hash Table - Customers", "Complexity Summary"]

    def build(self):
        self.columnconfigure(0, weight=1)
        self.rowconfigure(1, weight=1)
        bar = card(self, 14, 12)
        bar.grid(row=0, column=0, sticky="ew", pady=(0, 14))
        self.v = tk.StringVar(value=self.VIEWS[5])
        tk.Label(bar, text="Visualise live data structure:", font=font(10, True), bg=C["card"], fg=C["muted"]).pack(side="left", padx=(0, 8))
        cb = ttk.Combobox(bar, textvariable=self.v, values=self.VIEWS, state="readonly", width=34)
        cb.pack(side="left")
        cb.bind("<<ComboboxSelected>>", lambda _: self.refresh())
        r = card(self, 6, 6)
        r.grid(row=1, column=0, sticky="nsew")
        self.txt = tk.Text(r, font=("Consolas", 11), bg="#0f172a", fg="#e2e8f0", relief="flat", padx=16, pady=14, wrap="word", height=10)
        sb = ttk.Scrollbar(r, command=self.txt.yview)
        self.txt.configure(yscrollcommand=sb.set)
        sb.pack(side="right", fill="y")
        self.txt.pack(fill="both", expand=True)

    def refresh(self):
        s, v, L = self.sys, self.v.get(), []
        if v.startswith("Arrays"):
            L = ["ARRAY of room categories (index -> type, base price):"]
            L += [f"  [{i}] {t:<8} Rs {p:,}" for i, (t, p) in enumerate(ROOM_TYPES)]
            L += ["", "ARRAY of status counters:"] + [f"  {k:<12}: {n}" for k, n in s.room_status_counts().items()]
            L += ["", f"Room master array holds {len(s.rooms)} Room objects (used for sorting & binary search)."]
        elif v.startswith("Singly"):
            L = ["Customers - SINGLY LINKED LIST  (head -> ... -> None)", ""]
            L.append("HEAD -> " + " -> ".join(f"[{c.cid}]" for c in s.customers) + " -> None")
            L += ["", f"Size: {len(s.customers)}", "Insert at tail O(1) | Search/Delete O(n) | Traversal O(n)"]
        elif v.startswith("Doubly"):
            L = ["Bookings - DOUBLY LINKED LIST", ""]
            L.append("HEAD <-> " + " <-> ".join(f"[{b.bid}]" for b in s.bookings) + " <-> TAIL")
            L += ["", "Backward traversal (tail -> head):", "  " + "  ".join(b.bid for b in s.bookings.reverse()),
                  "", f"Size: {len(s.bookings)}"]
        elif v.startswith("Stack"):
            L = ["HISTORY STACK (LIFO) - top is the next action to be undone", ""]
            for i, (d, _) in enumerate(reversed(s.history.items)):
                L.append(("TOP -> " if i == 0 else "       ") + f"| {d}")
            if s.history.is_empty():
                L.append("(empty)")
            L += ["", "push O(1) | pop O(1) | peek O(1)"]
        elif v.startswith("Queue"):
            L = ["WAITING QUEUE (FIFO) - front is served first", ""]
            items = s.waiting.to_list()
            L.append("FRONT -> " + " -> ".join(f"[{w['cid']}:{w['rtype']}]" for w in items) + " -> REAR" if items else "(empty)")
            L += ["", "enqueue O(1) | dequeue O(1)"]
        elif v.startswith("BST - Rooms"):
            t = s.room_bst
            L = [f"ROOM BST   size={t.size}  height={t.height()}", "",
                 "Inorder   (Left, Root, Right) - sorted: " + " ".join(str(k) for k, _ in t.inorder()),
                 "", "Preorder  (Root, Left, Right):        " + " ".join(str(k) for k, _ in t.preorder()),
                 "", "Postorder (Left, Right, Root):        " + " ".join(str(k) for k, _ in t.postorder()),
                 "", "Search/insert/delete: O(log n) average, O(n) worst (skewed tree)"]
        elif v.startswith("BST - Cust"):
            t = s.cust_bst
            L = [f"CUSTOMER BST (key = customer ID)   size={t.size}  height={t.height()}", "",
                 "Inorder:   " + " ".join(k for k, _ in t.inorder()), "Preorder:  " + " ".join(k for k, _ in t.preorder()),
                 "Postorder: " + " ".join(k for k, _ in t.postorder())]
        elif v.startswith("Hash Table"):
            t = s.room_hash if "Rooms" in v else s.cust_hash
            L = [f"HASH TABLE   buckets={t.size}   items={t.count}   load factor={t.load_factor():.2f}   collisions={t.collisions}",
                 "hash(key) = (h*31 + ord(char)) mod size   |   collisions handled by chaining", ""]
            for i, b in enumerate(t.buckets):
                L.append(f"[{i:>2}] " + (" -> ".join(str(k) for k, _ in b) if b else "-"))
        else:
            L = ["COMPLEXITY SUMMARY", "",
                 "Linear search ............ O(n)", "Binary search (sorted) ... O(log n)",
                 "Hash table lookup ........ O(1) average", "BST search/insert ........ O(log n) average",
                 "Linked list search ....... O(n)", "Stack push/pop ........... O(1)", "Queue enqueue/dequeue ... O(1)",
                 "Bubble / Selection / Insertion sort ... O(n²)"]
        self.txt.config(state="normal")
        self.txt.delete("1.0", "end")
        self.txt.insert("1.0", "\n".join(L))
        self.txt.config(state="disabled")


# ============================================================================
#  ABOUT PAGE (project + group details)
# ============================================================================
class AboutPage(Page):
    MEMBERS = [("Furqan Zulfiqar", 34), ("Muhammad Shahid Shabbir", 13), ("Arsheen Zahra", 16),
               ("Hamna Maryam", 48), ("Anum Jabeen", 22)]
    DETAILS = [("University", "University of Layyah"), ("Department", "Department of Artificial Intelligence"),
               ("Program", "BS Artificial Intelligence"), ("Course", "Data Structures"),
               ("Semester", "3rd  •  Evening Section"), ("Instructor", "Mr. Safi Ullah"),
               ("Proposal Submission", "30-09-2026"), ("Built With", "Python 3  •  Tkinter GUI")]
    FEATURES = [("🛏", "Room Management", "Add, update, delete, search rooms with live status"),
                ("👥", "Customer Management", "Register, update, search customers with booking history"),
                ("📅", "Booking & Availability", "Overlap-safe booking, cancellation and waiting list"),
                ("🔑", "Check-in / Check-out", "Guest arrival and departure update room status"),
                ("💳", "Billing & Payment", "Room + extra charges, bill summary, paid status"),
                ("🔍", "Search & Sort", "Hash, BST, linear, binary search; 3 sorting algorithms"),
                ("📊", "Reports", "Availability, occupancy, bookings, revenue, CSV export"),
                ("↩", "Undo & Validation", "Stack-based undo and input checks on every form")]
    DS = [("Arrays", "Room categories (types & prices), room master list, status counters"),
          ("Classes / Structures", "Room, Customer, Booking and Payment records"),
          ("Singly Linked List", "Customer records: insert, delete, search, traversal"),
          ("Doubly Linked List", "Booking records; recent bookings read backwards"),
          ("Stack", "Undo / recent operation history (push, pop, peek)"),
          ("Queue", "Waiting list when rooms are full (enqueue, dequeue - FIFO)"),
          ("Binary Search Tree", "Room, customer and booking index; inorder, preorder, postorder"),
          ("Hash Table", "Instant lookup by room no / customer ID / booking ID; chaining for collisions"),
          ("Linear & Binary Search", "Search page: unsorted scan vs sorted halving"),
          ("Bubble / Selection / Insertion Sort", "Sort page: by price, name, date, room number"),
          ("Complexity", "O(n), O(log n), O(1) shown with live counters in Search, Sort and DS Lab")]

    def build(self):
        self.columnconfigure(0, weight=1)
        self.hero = tk.Canvas(self, height=px(118), highlightthickness=0, bg=C["side"])
        self.hero.grid(row=0, column=0, sticky="ew", pady=(0, 14))
        self.hero.bind("<Configure>", lambda e: self.draw_hero())
        # ---- project details
        c = card(self, 18, 14)
        c.grid(row=1, column=0, sticky="ew", pady=(0, 14))
        tk.Label(c, text="Project Details", font=font(13, True), bg=C["card"], fg=C["text"]).grid(row=0, column=0, columnspan=4, sticky="w", pady=(0, 8))
        c.columnconfigure(1, weight=1, uniform="d")
        c.columnconfigure(3, weight=1, uniform="d")
        for i, (k, v) in enumerate(self.DETAILS):
            r, col = 1 + i // 2, (i % 2) * 2
            tk.Label(c, text=k, font=font(9, True), bg=C["card"], fg=C["muted"], anchor="w", width=19).grid(row=r, column=col, sticky="w", pady=3)
            tk.Label(c, text=v, font=font(10, True), bg=C["card"], fg=C["text"], anchor="w").grid(row=r, column=col + 1, sticky="w", pady=3)
        ov = tk.Label(c, anchor="w", justify="left", font=font(10), bg=C["card"], fg=C["text"],
                      text="A practical hotel system where rooms, customers, bookings, payments and availability are stored, "
                           "searched, sorted and managed with core Data Structures (written from scratch, no database) - "
                           "so every feature can be explained with the structure and algorithm behind it.")
        ov.grid(row=6, column=0, columnspan=4, sticky="ew", pady=(10, 0))
        autowrap(ov)
        # ---- team
        t = card(self, 18, 14)
        t.grid(row=2, column=0, sticky="ew", pady=(0, 14))
        tk.Label(t, text="Project Team  (Group of 5)", font=font(13, True), bg=C["card"], fg=C["text"]).pack(anchor="w", pady=(0, 10))
        row = tk.Frame(t, bg=C["card"])
        row.pack(fill="x")
        palette = [C["primary"], C["teal"], C["purple"], C["warn"], C["bad"]]
        for i, (name, roll) in enumerate(self.MEMBERS):
            row.columnconfigure(i, weight=1, uniform="t")
            m = tk.Frame(row, bg="#f8fafc", highlightbackground=C["border"], highlightthickness=1, padx=8, pady=12)
            m.grid(row=0, column=i, sticky="nsew", padx=(0 if i == 0 else 8, 0))
            av = tk.Canvas(m, width=px(64), height=px(64), bg="#f8fafc", highlightthickness=0)
            av.pack()
            av.create_oval(2, 2, px(64) - 2, px(64) - 2, fill=palette[i], outline="")
            initials = "".join(w[0] for w in name.split()[:2]).upper()
            av.create_text(px(32), px(32), text=initials, font=font(16, True), fill="white")
            nl = tk.Label(m, text=name, font=font(10, True), bg="#f8fafc", fg=C["text"], justify="center")
            nl.pack(pady=(8, 4), fill="x")
            autowrap(nl)
            nl.config(justify="center")
            tk.Label(m, text=f"Roll No. {roll}", font=font(9, True), bg=palette[i], fg="white", padx=10, pady=3).pack()
        # ---- features
        f = card(self, 18, 14)
        f.grid(row=3, column=0, sticky="ew", pady=(0, 14))
        tk.Label(f, text="Key Features", font=font(13, True), bg=C["card"], fg=C["text"]).pack(anchor="w", pady=(0, 10))
        grid = tk.Frame(f, bg=C["card"])
        grid.pack(fill="x")
        for i, (ic, title, desc) in enumerate(self.FEATURES):
            grid.columnconfigure(i % 4, weight=1, uniform="f")
            g = tk.Frame(grid, bg="#f8fafc", highlightbackground=C["border"], highlightthickness=1, padx=12, pady=10)
            g.grid(row=i // 4, column=i % 4, sticky="nsew", padx=(0 if i % 4 == 0 else 8, 0), pady=(0 if i < 4 else 8, 0))
            tk.Label(g, text=ic, font=font(18), bg="#f8fafc").pack(anchor="w")
            tk.Label(g, text=title, font=font(10, True), bg="#f8fafc", fg=C["text"], anchor="w").pack(fill="x")
            dl = tk.Label(g, text=desc, font=font(9), bg="#f8fafc", fg=C["muted"], anchor="nw", justify="left")
            dl.pack(fill="x", pady=(2, 0))
            autowrap(dl)
        # ---- data structures used
        d = card(self, 18, 14)
        d.grid(row=4, column=0, sticky="ew", pady=(0, 14))
        tk.Label(d, text="Data Structures & Concepts Used", font=font(13, True), bg=C["card"], fg=C["text"]).pack(anchor="w", pady=(0, 10))
        for i, (k, v) in enumerate(self.DS):
            bg = "#f8fafc" if i % 2 == 0 else C["card"]
            rw = tk.Frame(d, bg=bg)
            rw.pack(fill="x")
            tk.Label(rw, text=k, font=font(10, True), bg=bg, fg=C["primary"], anchor="w", width=32, padx=10, pady=6).pack(side="left")
            vl = tk.Label(rw, text=v, font=font(10), bg=bg, fg=C["text"], anchor="w", justify="left", pady=6)
            vl.pack(side="left", fill="x", expand=True)
            autowrap(vl)
        tk.Label(self, text="University of Layyah  •  BS Artificial Intelligence  •  Data Structures Semester Project  •  2026",
                 font=font(9), bg=C["bg"], fg=C["muted"]).grid(row=5, column=0, pady=(0, 6))

    def draw_hero(self):
        c = self.hero
        w, h = c.winfo_width(), c.winfo_height()
        if w < 20:
            return
        c.delete("all")
        draw_gradient(c, w, h, "#0f172a", "#1e40af")
        for i in range(6):                                          # decorative gold stars
            x, y, r = w - px(40) - i * px(46), px(22) + (i % 2) * px(30), px(6 + (i % 3) * 2)
            c.create_polygon(x, y - r, x + r * .3, y - r * .3, x + r, y, x + r * .3, y + r * .3, x, y + r,
                             x - r * .3, y + r * .3, x - r, y, x - r * .3, y - r * .3, fill="#fbbf24", outline="")
        c.create_text(px(26), h * 0.30, text="HOTEL MANAGEMENT & BOOKING SYSTEM", anchor="w", font=font(19, True), fill="white")
        c.create_rectangle(px(26), h * 0.48, px(80), h * 0.48 + px(3), fill=C["gold"], outline="")
        c.create_text(px(26), h * 0.66, text="Data Structures  •  Semester Project  •  University of Layyah", anchor="w", font=font(11), fill="#bfdbfe")
        c.create_text(px(26), h * 0.84, text="Designed, coded and presented by a team of five students", anchor="w", font=font(9), fill="#93c5fd")


# ============================================================================
#  PART 7 : MAIN APPLICATION WINDOW
# ============================================================================
class NavItem(tk.Frame):
    """Sidebar item: gold active bar + smooth hover fade."""

    def __init__(self, parent, icon, text, command):
        super().__init__(parent, bg=C["side"], cursor="hand2")
        self.bar = tk.Frame(self, width=4, bg=C["side"])
        self.bar.pack(side="left", fill="y")
        self.lbl = tk.Label(self, text=f"  {icon}   {text}", anchor="w", font=font(10), bg=C["side"], fg="#cbd5e1", padx=12, pady=7)
        self.lbl.pack(side="left", fill="x", expand=True)
        self.active, self._cur, self._job = False, C["side"], None
        for w in (self, self.lbl):
            w.bind("<Button-1>", lambda e: command())
            w.bind("<Enter>", lambda e: self._fade(C["side2"]))
            w.bind("<Leave>", lambda e: self._fade(C["side2"] if self.active else C["side"]))

    def _paint(self, color):
        self._cur = color
        self.config(bg=color)
        self.lbl.config(bg=color)

    def _fade(self, target, steps=6):
        if self._job:
            self.after_cancel(self._job)
        start = self._cur

        def step(i):
            self._paint(lerp_color(start, target, i / steps))
            if i < steps:
                self._job = self.after(14, lambda: step(i + 1))
        step(1)

    def set_active(self, a):
        self.active = a
        self.bar.config(bg=C["gold"] if a else C["side"])
        self.lbl.config(fg=C["gold"] if a else "#cbd5e1", font=font(10, a))
        self._fade(C["side2"] if a else C["side"])


class App(tk.Tk):
    NAV = [("Dashboard", "🏠", DashboardPage), ("Rooms", "🛏", RoomsPage), ("Customers", "👥", CustomersPage),
           ("Bookings", "📅", BookingsPage), ("Check-in / out", "🔑", CheckPage), ("Billing", "💳", BillingPage),
           ("Search", "🔍", SearchPage), ("Sort", "⇅", SortPage), ("Reports", "📊", ReportsPage),
           ("Waiting & Undo", "⏳", WaitingPage), ("DS Lab", "🧪", LabPage), ("About", "ℹ", AboutPage)]
    SUBTITLES = {"Dashboard": "Live overview of rooms, guests and revenue",
                 "Rooms": "Register and manage hotel rooms", "Customers": "Guest records and booking history",
                 "Bookings": "Check availability and reserve rooms", "Check-in / out": "Arrivals, departures and extra charges",
                 "Billing": "Invoices and payments", "Search": "Hash, BST, linear and binary search",
                 "Sort": "Bubble, selection and insertion sort", "Reports": "Availability, occupancy and revenue",
                 "Waiting & Undo": "Queue (FIFO) and history stack (LIFO)", "DS Lab": "See the data structures working live",
                 "About": "Project details and group members"}

    def __init__(self):
        super().__init__()
        global SCALE, APP, SCROLLER
        SCALE = min(2.5, max(1.0, float(self.tk.call("tk", "scaling")) / (96 / 72)))
        APP, SCROLLER = self, SmoothScroller()
        self.title(f"{APP_NAME} - Hotel Management & Booking System")
        self.set_icon()
        sw, sh = self.winfo_screenwidth(), self.winfo_screenheight()
        w, h = min(int(sw * 0.92), px(1500)), min(int(sh * 0.88), px(900))
        self.geometry(f"{w}x{h}+{(sw - w) // 2}+{max(0, (sh - h) // 2 - 20)}")
        self.minsize(min(int(sw * 0.8), px(980)), min(int(sh * 0.75), px(620)))
        self.configure(bg=C["bg"])
        self.sys = HotelSystem()
        self._toast_job = self._anim = None
        self.setup_style()
        self.build_sidebar()
        self.build_main()
        self.pages, self.navbtns, self.current = {}, {}, None
        for name, icon, cls in self.NAV:
            page = cls(self)
            page.wrap.place(x=0, y=0, relwidth=1, relheight=1)
            self.pages[name] = page
            self.bind_scroll(page)
            item = NavItem(self.nav, icon, name, lambda n=name: self.show(n))
            item.pack(fill="x")
            self.navbtns[name] = item
        for ev in ("<MouseWheel>", "<Button-4>", "<Button-5>"):
            self.bind_all(ev, self.on_wheel)
        self.show("Dashboard", animate=False)
        self.after(250, self.pages["Dashboard"].play)
        self.tick()
        self.protocol("WM_DELETE_WINDOW", self.on_close)

    # ------------------------------------------------------------ setup
    def set_icon(self):
        self.logo_img = None
        try:
            self.icon_img = tk.PhotoImage(data=ICON_B64)
            self.iconphoto(True, self.icon_img)
            self.logo_img = tk.PhotoImage(data=LOGO_B64)
        except tk.TclError:
            pass

    def setup_style(self):
        s = ttk.Style(self)
        s.theme_use("clam")
        s.configure("Treeview", background="white", fieldbackground="white", foreground=C["text"], rowheight=px(30),
                    font=font(10), borderwidth=0)
        s.configure("Treeview.Heading", background=C["side"], foreground="white", font=font(10, True), relief="flat", padding=8)
        s.map("Treeview.Heading", background=[("active", C["side2"])])
        s.map("Treeview", background=[("selected", "#dbeafe")], foreground=[("selected", C["text"])])
        s.configure("TCombobox", padding=5)
        s.configure("TEntry", padding=6)
        s.configure("TSpinbox", padding=5)
        s.configure("Vertical.TScrollbar", background="#cbd5e1", troughcolor=C["bg"], bordercolor=C["bg"], arrowcolor=C["muted"])

    def build_sidebar(self):
        side = tk.Frame(self, bg=C["side"], width=px(250))
        side.pack(side="left", fill="y")
        side.pack_propagate(False)
        logo = tk.Frame(side, bg=C["side"])
        logo.pack(fill="x", padx=16, pady=(18, 8))
        if self.logo_img:
            tk.Label(logo, image=self.logo_img, bg=C["side"]).pack(side="left")
        else:
            tk.Label(logo, text="🏨", font=font(26), bg=C["side"], fg=C["gold"]).pack(side="left")
        txt = tk.Frame(logo, bg=C["side"])
        txt.pack(side="left", padx=(10, 0))
        tk.Label(txt, text="LAYYAH GRAND", font=font(12, True), bg=C["side"], fg="white").pack(anchor="w")
        tk.Label(txt, text="HOTEL & BOOKING", font=font(8, True), bg=C["side"], fg=C["gold"]).pack(anchor="w")
        tk.Frame(side, bg=C["gold"], height=2).pack(fill="x", padx=18, pady=(4, 10))
        self.nav = tk.Frame(side, bg=C["side"])
        self.nav.pack(fill="x")
        tk.Label(side, text="Data Structures Project\nUniversity of Layyah", font=font(8), bg=C["side"], fg="#64748b").pack(side="bottom", pady=12)

    def build_main(self):
        main = tk.Frame(self, bg=C["bg"])
        main.pack(side="left", fill="both", expand=True)
        head = tk.Frame(main, bg=C["card"], highlightbackground=C["border"], highlightthickness=1)
        head.pack(fill="x")
        left = tk.Frame(head, bg=C["card"])
        left.pack(side="left", padx=24, pady=10)
        self.title_lbl = tk.Label(left, text="", font=font(17, True), bg=C["card"], fg=C["text"])
        self.title_lbl.pack(anchor="w")
        self.sub_lbl = tk.Label(left, text="", font=font(9), bg=C["card"], fg=C["muted"])
        self.sub_lbl.pack(anchor="w")
        right = tk.Frame(head, bg=C["card"])
        right.pack(side="right", padx=24)
        Btn(right, "↺ Reset Sample Data", self.reset_data, C["bg"], fg=C["muted"], size=9, pady=5, padx=10).pack(side="right", padx=(14, 0))
        self.clock = tk.Label(right, text="", font=font(10, True), bg=C["card"], fg=C["muted"])
        self.clock.pack(side="right")
        self.status = tk.Label(main, text="Welcome! System ready.", font=font(10, True), bg=C["card"], fg=C["good"], anchor="w", padx=24, pady=8)
        self.status.pack(side="bottom", fill="x")
        self.container = tk.Frame(main, bg=C["bg"])
        self.container.pack(fill="both", expand=True, padx=(24, 10), pady=(16, 12))

    # ------------------------------------------------------------ scrolling
    def bind_scroll(self, w):
        if isinstance(w, (ttk.Treeview, tk.Text)):
            bind_smooth(w)
        for ch in w.winfo_children():
            self.bind_scroll(ch)

    def scroll_page(self, st):
        cv = self.pages[self.current].wrap.canvas
        a, b = cv.yview()
        if (st < 0 and a > 0) or (st > 0 and b < 1):
            SCROLLER.scroll(cv, st * 4)

    def on_wheel(self, e):
        if "popdown" in str(e.widget):          # let open combobox lists scroll themselves
            return
        self.scroll_page(wheel_steps(e))

    # ------------------------------------------------------------ navigation + page animation
    def show(self, name, animate=True):
        if self._anim:
            self.after_cancel(self._anim)
            self._anim = None
            for p in self.pages.values():
                p.wrap.place_configure(x=0)
        prev, self.current = self.current, name
        for n, b in self.navbtns.items():
            b.set_active(n == name)
        self.title_lbl.config(text=name)
        self.sub_lbl.config(text=self.SUBTITLES.get(name, ""))
        page = self.pages[name]
        page.refresh()
        page.wrap.canvas.yview_moveto(0)
        page.wrap.tkraise()
        page.play()                              # page-specific animation starts together with the slide
        width = self.container.winfo_width()
        if not animate or prev == name or width < 100:
            page.wrap.place_configure(x=0)
            return
        steps = 14

        def frame(i):
            t = i / steps
            page.wrap.place_configure(x=int(width * 0.12 * (1 - t) ** 3))     # slide in from the right, ease-out
            if i < steps:
                self._anim = self.after(15, lambda: frame(i + 1))
            else:
                self._anim = None
                page.wrap.place_configure(x=0)
        frame(0)

    # ------------------------------------------------------------ actions
    def refresh_all(self):
        for p in self.pages.values():
            p.refresh()

    def notify(self, msg, kind="ok"):
        color = {"ok": C["good"], "bad": C["bad"], "warn": C["warn"]}[kind]
        self.status.config(text=("✔  " if kind == "ok" else "⚠  ") + msg, fg=color)
        if self._toast_job:
            self.after_cancel(self._toast_job)
        self._toast_job = self.after(7000, lambda: self.status.config(text="Ready.", fg=C["muted"]))

    def act(self, fn, ok_msg=None):
        """Run a business action; show validation errors, save data, refresh all pages."""
        try:
            result = fn()
        except ValueError as e:
            messagebox.showerror("Cannot complete action", str(e))
            return False, None
        self.sys.save()
        self.refresh_all()
        if ok_msg:
            self.notify(ok_msg(result) if callable(ok_msg) else ok_msg)
        return True, result

    def reset_data(self):
        if messagebox.askyesno("Reset", "Delete all current data and load the sample data again?"):
            self.sys.seed()
            self.refresh_all()
            self.notify("Sample data restored.")

    def tick(self):
        self.clock.config(text=datetime.now().strftime("%a, %d %b %Y   |   %I:%M:%S %p"))
        self.after(1000, self.tick)

    def on_close(self):
        self.sys.save()
        self.destroy()


# ============================================================================
#  EMBEDDED HOTEL ICON (PNG, base64) - window icon + sidebar logo
# ============================================================================
ICON_B64 = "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"
LOGO_B64 = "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"


if __name__ == "__main__":
    try:                                  # sharper text on Windows
        from ctypes import windll
        windll.shcore.SetProcessDpiAwareness(1)
    except Exception:
        pass
    App().mainloop()
